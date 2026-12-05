module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles K. Assaad, Emilie Devijver, Eric
   Gaussier, Gregor Gössler, Anouar Meynaoui, "Identifiability of total effects from
   abstractions of time series causal graphs", arXiv:2310.14691,
   https://arxiv.org/abs/2310.14691. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14691.SCGIdentifiability

/-!
# Non-Identifiable Examples and Abstracted Graph Illustrations

Formalizes the abstraction non-injectivity graphs, active vs. non-active ambiguous path
contrasts, the four non-identifiable SCG examples violating the sufficient identifiability
conditions, and the outcome self-loop removal construction from Assaad, Devijver, Gaussier,
Gössler, and Meynaoui (`arXiv:2310.14691`, UAI 2024 camera-ready source
`Identification_Summary_UAI24_Camera_Ready.tex`) under standard Lean axioms.

## Main declarations

- Abstraction non-injectivity: `fig0FTCG1`, `fig0FTCG2`, `fig0FTCG3`, `fig0ESCG1`, `fig0ESCG2`,
  `fig0ESCG3`, `fig0SCG`, `fig0_properties`.
- Non-identifiable SCGs: `fig1SCG`, `fig1FTCG1`, `fig1FTCG2`, `fig1_not_identifiableCond`,
  `fig1_ambiguous_vertex`, `fig1_no_backdoor`, `fig1_not_doFreeIdentifiable`,
  `fig1_no_validAdjustmentSet`; `fig2SCG`, `fig2FTCG1`, `fig2FTCG2`, `fig2_not_identifiableCond`,
  `fig2_ambiguous_vertex`, `fig2_no_backdoor`, `fig2_no_validAdjustmentSet`; `fig3SCG`,
  `fig3FTCG1`, `fig3FTCG2`, `fig3_not_identifiableCond`, `fig3_ambiguous_vertex`,
  `fig3_no_backdoor`, `fig3_not_doFreeIdentifiable`, `fig3_no_validAdjustmentSet`; `fig4SCG`,
  `fig4FTCG1`, `fig4FTCG2`, `fig4_not_identifiableCond`, `fig4_ambiguous_vertex`,
  `fig4_no_backdoor`, `fig4_not_doFreeIdentifiable`, `fig4_no_validAdjustmentSet`.
- Walk contrast and self-loop removal: `property1_example_walk`, `fig4NoYLoopSCG`,
  `fig4NoYLoop_identifiable`.

## Source correspondence

- `\label{fig:example}` (`figure0.tex`, `Identification_Summary_UAI24_Camera_Ready.tex:234-241`):
  `fig0FTCG1..3`, `fig0ESCG1..3`, `fig0SCG`, `fig0_properties`.
- Example (`447-449`, `figure4.tex`): `property1_example_walk`.
- Examples `\label{example:1}`–`\label{example:4}` (`figure1.tex`–`figure4.tex`, `530-582`):
  `fig1..4SCG`, `fig1..4FTCG1..2`, `fig1..4_candidates`, `fig1..4_not_identifiableCond`,
  `fig1..4_ambiguous_vertex`, `fig1..4_no_backdoor`, `fig1/3/4_not_doFreeIdentifiable`,
  `fig1..4_no_validAdjustmentSet`.
- Self-loop removal remark (`584`): `fig4NoYLoopSCG`, `fig4NoYLoop_identifiable`.

## Formalization Notes

None.
-/

public section

open Function Relation ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2310_14691

universe u

/-! ### Section 1: Graph Builders and Shared Bool CPT Marginalization Helpers -/
section Helpers

private lemma ftcg_acyclic_of_rank {V : Type*} (r : V → ℤ) {E : V × ℤ → V × ℤ → Prop}
    (h : ∀ ⦃a b : V × ℤ⦄, E a b → 4 * a.2 + r a.1 < 4 * b.2 + r b.1) :
    (⟨E⟩ : Digraph (V × ℤ)).IsAcyclic := fun _ hv ↦ by
  suffices ∀ {a b : V × ℤ}, TransGen E a b → 4 * a.2 + r a.1 < 4 * b.2 + r b.1 from
    lt_irrefl _ (this hv)
  intro a b hab; induction hab with
  | single h1 => exact h h1 | tail _ hbc ih => exact ih.trans (h hbc)

private def mkFTCG {n : ℕ} (r : Fin n → ℤ) (m : ℕ) (step : Fin n → Fin n → ℤ → Prop)
    (hstep : ∀ ⦃u v : Fin n⦄ ⦃d : ℤ⦄, step u v d → 0 ≤ d ∧ d ≤ m ∧ r u < 4 * d + r v) :
    FTCG (Fin n) where
  graph := ⟨fun a b ↦ step a.1 b.1 (b.2 - a.2)⟩; maxLag := m
  acyclic := ftcg_acyclic_of_rank r fun a b h ↦ by have := (hstep h).2.2; omega
  temporal_priority := fun _ _ _ _ h ↦ by have := (hstep h).1; omega
  lag_le := fun _ _ _ _ h ↦ (hstep h).2.1
  time_consistent := fun _ _ _ _ _ ↦ by simp only [add_sub_add_right_eq_sub]

private def mkFTCG1 {n : ℕ} (r : Fin n → Fin 3) (E₀ E₁ : Fin n → Fin n → Prop)
    (h0 : ∀ u v, E₀ u v → (r u : ℕ) < r v) : FTCG (Fin n) :=
  mkFTCG (fun u ↦ (r u : ℤ)) 1 (fun u v d ↦ (d = 0 ∧ E₀ u v) ∨ (d = 1 ∧ E₁ u v)) fun u v d h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, _⟩
    · exact ⟨le_rfl, zero_le_one, by have := h0 u v h; omega⟩
    · exact ⟨zero_le_one, le_rfl, by have := (r u).isLt; omega⟩

private lemma mkFTCG1_adj {n : ℕ} (r : Fin n → Fin 3) (E₀ E₁ : Fin n → Fin n → Prop)
    (h0 : ∀ u v, E₀ u v → (r u : ℕ) < r v) (a b : Fin n × ℤ) :
    (mkFTCG1 r E₀ E₁ h0).graph.Adj a b ↔
      (b.2 = a.2 ∧ E₀ a.1 b.1) ∨ (b.2 = a.2 + 1 ∧ E₁ a.1 b.1) := by
  simp only [mkFTCG1, mkFTCG, sub_eq_iff_eq_add, zero_add, add_comm 1 a.2]

private lemma cand_of_step {n : ℕ} (Gs : Digraph (Fin n)) {m : ℕ} {Gf : FTCG (Fin n)}
    (hm : Gf.maxLag = m) (hiff : ∀ u v : Fin n, Gs.Adj u v ↔
      ∃ ℓ : Fin (m + 1), Gf.graph.Adj (u, 0) (v, (ℓ : ℤ))) :
    IsCandidateFTCGOfSCG Gs m Gf := by
  rw [isCandidateFTCGOfSCG_iff]; refine ⟨hm, ?_⟩; ext u v; rw [derivedSCG_adj, hm, hiff]
  refine ⟨fun ⟨ℓ, hℓ, h⟩ ↦ ⟨⟨ℓ, Nat.lt_succ_of_le hℓ⟩, ?_⟩,
    fun ⟨ℓ, h⟩ ↦ ⟨ℓ, Nat.lt_succ_iff.mp ℓ.2, ?_⟩⟩
  · simpa using (Gf.time_consistent (u := u) (v := v) (t₁ := -(ℓ : ℤ)) (t₂ := 0) (δ := ℓ)).mp h
  · simpa using (Gf.time_consistent (u := u) (v := v) (t₁ := 0) (t₂ := ℓ) (δ := -(ℓ : ℤ))).mp h

private lemma escg_of_adj {n m : ℕ} {Gf : FTCG (Fin n)} {Ge : Digraph (Fin n × Bool)}
    (hm : Gf.maxLag = m)
    (htt : ∀ u v : Fin n, Ge.Adj (u, true) (v, true) ↔ Gf.graph.Adj (u, 0) (v, 0))
    (hft : ∀ u v : Fin n, Ge.Adj (u, false) (v, true) ↔
      ∃ ℓ : Fin m, Gf.graph.Adj (u, 0) (v, (ℓ : ℤ) + 1))
    (hff : ∀ a : Fin n × Bool, ∀ b1 : Fin n, ¬ Ge.Adj a (b1, false)) : derivedESCG Gf = Ge := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩; cases b2
  · simpa [derivedESCG_adj] using hff (a1, a2) b1
  · cases a2
    · simp only [derivedESCG_adj_false_true, hm, hft]
      refine ⟨fun ⟨ℓ, _, _, h⟩ ↦ ⟨⟨ℓ - 1, by omega⟩, ?_⟩,
        fun ⟨ℓ, h⟩ ↦ ⟨ℓ + 1, by omega, by omega, ?_⟩⟩
      · have h1 := (Gf.time_consistent (u := a1) (v := b1) (t₁ := -(ℓ : ℤ)) (t₂ := 0)
          (δ := ℓ)).mp h
        rwa [neg_add_cancel, zero_add, show (ℓ : ℤ) = ((ℓ - 1 : ℕ) : ℤ) + 1 by omega] at h1
      · have h1 := (Gf.time_consistent (u := a1) (v := b1) (t₁ := 0) (t₂ := (ℓ : ℤ) + 1)
          (δ := -((ℓ : ℤ) + 1))).mp h
        rwa [zero_add, add_neg_cancel,
          show -((ℓ : ℤ) + 1) = -((ℓ + 1 : ℕ) : ℤ) by push_cast; rfl] at h1
    · simp only [derivedESCG_adj_true_true, htt]

private noncomputable def pairProb (a b : Bool) : ℝ := if a = b then 3 / 4 else 1 / 4
private lemma pairProb_pos (a b : Bool) : 0 < pairProb a b := by
  cases a <;> cases b <;> norm_num [pairProb]
private lemma pairProb_symm (a b : Bool) : pairProb a b = pairProb b a := by
  cases a <;> cases b <;> rfl
private lemma isProbDist_pairProb (a : Bool) : IsProbDist (pairProb a) :=
  isProbDist_iff.mpr ⟨fun b ↦ (pairProb_pos a b).le,
    by rw [Fintype.sum_bool]; cases a <;> norm_num [pairProb]⟩
private lemma isProbDist_unifBool : IsProbDist (fun _ : Bool ↦ (1 / 2 : ℝ)) :=
  isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by rw [Fintype.sum_bool]; norm_num⟩

private noncomputable def coreCPT {U : Type*} (D : Digraph U) (S : Finset U) {k : ℕ}
    (ι : Fin k ↪ U) (pa : Fin k → Option (Fin k)) (s : S)
    (u : (D.induce (S : Set U)).inNeighborSet s → Bool) : Bool → ℝ := by
  classical
  exact if h : ∃ i, ι i = s.1 then match pa h.choose with
    | some j => if hj : ∃ _ : ι j ∈ S, D.Adj (ι j) s.1 then pairProb
        (u ⟨⟨ι j, hj.1⟩, Digraph.mem_inNeighborSet_iff.mpr (Digraph.induce_adj.mpr hj.2)⟩)
      else fun _ ↦ 1 / 2
    | none => fun _ ↦ 1 / 2
  else fun _ ↦ 1 / 2

private lemma isCondProbTableFamily_coreCPT {U : Type*} (D : Digraph U) (S : Finset U) {k : ℕ}
    (ι : Fin k ↪ U) (pa : Fin k → Option (Fin k)) :
    IsCondProbTableFamily (α := fun _ : S ↦ Bool) (D.induce ↑S) (coreCPT D S ι pa) := by
  classical
  intro s u; dsimp only [coreCPT]; split_ifs with h
  · cases pa h.choose with | none => exact isProbDist_unifBool | some _ =>
      dsimp only; split_ifs; exacts [isProbDist_pairProb _, isProbDist_unifBool]
  · exact isProbDist_unifBool

private noncomputable def coreJoint {k : ℕ} (pa : Fin k → Option (Fin k)) (ω : Fin k → Bool) :
    ℝ := ∏ i : Fin k, match pa i with | some j => pairProb (ω j) (ω i) | none => 1 / 2
private noncomputable def coreDoJoint {k : ℕ} (pa : Fin k → Option (Fin k)) (i₀ : Fin k)
    (a₀ : Bool) (ω : Fin k → Bool) : ℝ :=
  ∏ i : Fin k, if i = i₀ then (if ω i₀ = a₀ then 1 else 0)
    else match pa i with | some j => pairProb (ω j) (ω i) | none => 1 / 2

private noncomputable def eSplit {U : Type*} [DecidableEq U] {S : Finset U} {k : ℕ}
    (ι : Fin k ↪ U) (hι : ∀ i, ι i ∈ S) : S ≃ Fin k ⊕ {s : S // s.1 ∉ Set.range ι} := by
  classical
  exact
    { toFun := fun s ↦ if h : ∃ i, ι i = s.1 then .inl h.choose else .inr ⟨s, h⟩
      invFun := Sum.elim (fun i ↦ ⟨ι i, hι i⟩) Subtype.val
      left_inv := fun s ↦ by dsimp only; split_ifs with h; exacts [Subtype.ext h.choose_spec, rfl]
      right_inv := fun x ↦ by
        rcases x with i | s <;> dsimp only <;> split_ifs with h
        exacts [congrArg Sum.inl (ι.injective h.choose_spec), (h ⟨i, rfl⟩).elim,
          (s.2 h).elim, rfl] }

private lemma prod_eSplit {U : Type*} [DecidableEq U] {S : Finset U} {k : ℕ} (ι : Fin k ↪ U)
    (hι : ∀ i, ι i ∈ S) (f : S → ℝ) : (∏ s : S, f s) =
      (∏ i : Fin k, f ⟨ι i, hι i⟩) * ∏ s : {s : S // s.1 ∉ Set.range ι}, f s.1 := by
  classical
  rw [← Fintype.prod_equiv (eSplit ι hι).symm _ _ fun _ ↦ rfl, Fintype.prod_sum_type]; rfl

private lemma coreJoint_factor {U : Type*} {D : Digraph U} {S : Finset U} {k : ℕ}
    (ι : Fin k ↪ U) (hι : ∀ i, ι i ∈ S) (pa : Fin k → Option (Fin k))
    (hpa : ∀ i j, pa i = some j → D.Adj (ι j) (ι i)) (ω : S → Bool) (i : Fin k) :
    coreCPT D S ι pa ⟨ι i, hι i⟩ (fun v ↦ ω v.1) (ω ⟨ι i, hι i⟩) =
      match pa i with
      | some j => pairProb (ω ⟨ι j, hι j⟩) (ω ⟨ι i, hι i⟩) | none => 1 / 2 := by
  classical
  dsimp only [coreCPT]; split_ifs with h
  · rw [ι.injective h.choose_spec]; cases hp : pa i with | none => rfl | some j =>
      dsimp only; split_ifs with hj; exacts [rfl, (hj ⟨hι j, hpa i j hp⟩).elim]
  · exact (h ⟨i, rfl⟩).elim

private lemma bayesianJointDist_coreCPT {U : Type*} [DecidableEq U] {D : Digraph U} {S : Finset U}
    {k : ℕ} (ι : Fin k ↪ U) (hι : ∀ i, ι i ∈ S) (pa : Fin k → Option (Fin k))
    (hpa : ∀ i j, pa i = some j → D.Adj (ι j) (ι i)) (ω : S → Bool) :
    bayesianJointDist (α := fun _ : S ↦ Bool) (D.induce ↑S) (coreCPT D S ι pa) ω =
      coreJoint pa (fun i ↦ ω ⟨ι i, hι i⟩) *
        ∏ _ : {s : S // s.1 ∉ Set.range ι}, (1 / 2 : ℝ) := by
  classical
  rw [bayesianJointDist_apply, prod_eSplit ι hι]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ coreJoint_factor ι hι pa hpa ω i)
    (Finset.prod_congr rfl fun s _ ↦ ?_)
  dsimp only [coreCPT]; split_ifs with h; exacts [(s.2 ⟨h.choose, h.choose_spec⟩).elim, rfl]

private lemma bayesianJointDist_coreCPT_pos {U : Type*} {D : Digraph U} {S : Finset U} {k : ℕ}
    (ι : Fin k ↪ U) (pa : Fin k → Option (Fin k)) (ω : S → Bool) :
    0 < bayesianJointDist (α := fun _ : S ↦ Bool) (D.induce ↑S) (coreCPT D S ι pa) ω := by
  classical
  rw [bayesianJointDist_apply]; refine Finset.prod_pos fun s _ ↦ ?_
  dsimp only [coreCPT]; split_ifs with h
  · cases pa h.choose with | none => norm_num | some _ =>
      dsimp only; split_ifs; exacts [pairProb_pos _ _, by norm_num]
  · norm_num

private lemma interventionalJointDist_coreCPT {U : Type*} [DecidableEq U] {D : Digraph U}
    {S : Finset U} {k : ℕ} (ι : Fin k ↪ U) (hι : ∀ i, ι i ∈ S) (pa : Fin k → Option (Fin k))
    (hpa : ∀ i j, pa i = some j → D.Adj (ι j) (ι i)) (i₀ : Fin k) (a₀ : Bool) (ω : S → Bool) :
    interventionalJointDist (α := fun _ : S ↦ Bool) (D.induce ↑S) (coreCPT D S ι pa)
        ⟨ι i₀, hι i₀⟩ a₀ ω = coreDoJoint pa i₀ a₀ (fun i ↦ ω ⟨ι i, hι i⟩) *
          ∏ _ : {s : S // s.1 ∉ Set.range ι}, (1 / 2 : ℝ) := by
  classical
  rw [interventionalJointDist_apply, bayesianJointDist_apply, prod_eSplit ι hι]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ ↦ ?_) (Finset.prod_congr rfl fun s _ ↦ ?_)
  · by_cases hi : i = i₀
    · subst hi; rw [ite_eq_left_iff.mpr fun h' ↦ absurd rfl h']
      by_cases ha : ω ⟨ι i, hι i⟩ = a₀
      · rw [ite_eq_left_iff.mpr fun h' ↦ absurd ha h', ha, interveneCPT_self_apply]
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' ha]; exact interveneCPT_self_of_ne _ _ _ ha _
    · rw [interveneCPT_of_ne _ _ fun h ↦ hi (ι.injective (congrArg Subtype.val h)),
        ite_eq_right_iff.mpr fun h' ↦ absurd h' hi]; exact coreJoint_factor ι hι pa hpa ω i
  · rw [interveneCPT_of_ne _ _ fun h ↦ s.2 ⟨i₀, congrArg Subtype.val h.symm⟩]
    dsimp only [coreCPT]; split_ifs with h; exacts [(s.2 ⟨h.choose, h.choose_spec⟩).elim, rfl]

private lemma fintype_sum_eq {β : Type*} (i₁ i₂ : Fintype β) (f : β → ℝ) :
    @Finset.sum β ℝ _ (@Finset.univ β i₁) f = @Finset.sum β ℝ _ (@Finset.univ β i₂) f :=
  congrArg (fun i ↦ @Finset.sum β ℝ _ (@Finset.univ β i) f) (Subsingleton.elim i₁ i₂)

private lemma sum_equiv_any {α β : Type*} {i₁ : Fintype α} [Fintype β]
    (e : α ≃ β) (f : α → ℝ) (g : β → ℝ) (h : ∀ x, f x = g (e x)) :
    @Finset.sum α ℝ _ (@Finset.univ α i₁) f = ∑ y : β, g y := by
  let _ : Fintype α := i₁
  exact Fintype.sum_equiv e f g h

private lemma sum_const_half_eq_one (C : Type*) [Fintype C] {iC : Fintype (C → Bool)} :
    (@Finset.sum (C → Bool) ℝ _ (@Finset.univ (C → Bool) iC) fun _ ↦
      ∏ _ : C, (1 / 2 : ℝ)) = 1 := by
  classical
  have h := (Fintype.prod_sum (fun (_ : C) (_ : Bool) ↦ (1 / 2 : ℝ))).symm
  simp only [Fintype.sum_bool] at h
  exact (fintype_sum_eq _ _ _).trans (h.trans (Finset.prod_eq_one fun _ _ ↦ by norm_num))

private lemma sum_proj_split {U : Type*} [DecidableEq U] {S : Finset U} {k : ℕ} (ι : Fin k ↪ U)
    (hι : ∀ i, ι i ∈ S) (R : (Fin k → Bool) → Prop) [DecidablePred R]
    (S₂ : ({s : S // s.1 ∉ Set.range ι} → Bool) → Prop) [DecidablePred S₂]
    (g : (Fin k → Bool) → ℝ) (c : ℝ) (f : (S → Bool) → ℝ)
    (hf : ∀ ω, f ω = g (fun i ↦ ω ⟨ι i, hι i⟩) * c)
    {iF : Fintype (S → Bool)} {P : (S → Bool) → Prop} {dP : DecidablePred P}
    (hP : ∀ ω, P ω ↔ R (fun i ↦ ω ⟨ι i, hι i⟩) ∧ S₂ (fun c' ↦ ω c'.1)) :
    (@Finset.sum (S → Bool) ℝ _ (@Finset.univ (S → Bool) iF) fun ω ↦
      @ite ℝ (P ω) (dP ω) (f ω) 0) =
      (∑ τ : Fin k → Bool, if R τ then g τ else 0) *
        ∑ y : {s : S // s.1 ∉ Set.range ι} → Bool, if S₂ y then c else 0 := by
  classical
  let e := (Equiv.arrowCongr (eSplit ι hι) (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin k) {s : S // s.1 ∉ Set.range ι} Bool)
  refine (Fintype.sum_equiv e _
    (fun p ↦ (if R p.1 then g p.1 else 0) * if S₂ p.2 then c else 0) fun ω ↦ ?_).trans ?_
  · change (@ite ℝ (P ω) (dP ω) (f ω) 0) =
      (if R (fun i ↦ ω ⟨ι i, hι i⟩) then g _ else 0) * (if S₂ (fun c' ↦ ω c'.1) then c else 0)
    by_cases hA : R (fun i ↦ ω ⟨ι i, hι i⟩) <;> by_cases hB : S₂ (fun c' ↦ ω c'.1)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hP ω).mpr ⟨hA, hB⟩) h,
        ite_eq_left_iff.mpr fun h ↦ (h hA).elim, ite_eq_left_iff.mpr fun h ↦ (h hB).elim]
      exact hf ω
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ((hP ω).mp h).2 hB,
        ite_eq_right_iff.mpr fun h ↦ (hB h).elim, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ((hP ω).mp h).1 hA,
        ite_eq_right_iff.mpr fun h ↦ (hA h).elim, zero_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ((hP ω).mp h).1 hA,
        ite_eq_right_iff.mpr fun h ↦ (hA h).elim, zero_mul]
  · rw [Fintype.sum_prod_type]
    exact (Finset.sum_mul_sum Finset.univ Finset.univ
      (fun x ↦ if R x then g x else 0) (fun y ↦ if S₂ y then c else 0)).symm.trans
      (congrArg₂ (· * ·) (fintype_sum_eq _ _ _) (fintype_sum_eq _ _ _))

private lemma cylinderMarginal_proj_fin {U : Type*} [DecidableEq U] {S : Finset U} {k : ℕ}
    (ι : Fin k ↪ U) (hι : ∀ i, ι i ∈ S) (g : (Fin k → Bool) → ℝ) (f : (S → Bool) → ℝ)
    (hf : ∀ ω, f ω = g (fun i ↦ ω ⟨ι i, hι i⟩) *
      ∏ _ : {s : S // s.1 ∉ Set.range ι}, (1 / 2 : ℝ)) (j₀ : Fin k) (b₀ : Bool) :
    cylinderMarginal f {⟨ι j₀, hι j₀⟩}
        (singletonConfig (α := fun _ ↦ Bool) ⟨ι j₀, hι j₀⟩ b₀) =
      ∑ ω₁ : Fin k → Bool, if ω₁ j₀ = b₀ then g ω₁ else 0 := by
  classical
  rw [cylinderMarginal_eq_sum]
  refine (sum_proj_split ι hι (fun τ ↦ τ j₀ = b₀) (fun _ ↦ True) g _ f hf fun ω ↦ by
    simp only [Set.mem_singleton_iff, forall_eq, singletonConfig_self, and_true]).trans ?_
  simp only [↓reduceIte]; rw [sum_const_half_eq_one, mul_one]

private lemma sum_fin_step {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    (∑ ω, f ω) = ∑ a : Bool, ∑ τ : Fin n → Bool, f (Matrix.vecCons a τ) :=
  (Fintype.sum_equiv (⟨fun ω ↦ (ω 0, fun i ↦ ω i.succ), fun p ↦ Matrix.vecCons p.1 p.2,
    fun _ ↦ funext (Fin.cases rfl fun _ ↦ rfl), fun _ ↦ Prod.ext rfl rfl⟩ : _ ≃ _) f
    (fun p ↦ f (Matrix.vecCons p.1 p.2)) fun _ ↦
    congrArg f (funext (Fin.cases rfl fun _ ↦ rfl))).trans (Fintype.sum_prod_type _)
private lemma sum_fin0 (f : (Fin 0 → Bool) → ℝ) : (∑ ω, f ω) = f ![] :=
  (Fintype.sum_unique f).trans (congrArg f (Subsingleton.elim _ _))
private lemma sum_fin1 (f : (Fin 1 → Bool) → ℝ) : (∑ ω, f ω) = ∑ a, f ![a] :=
  (sum_fin_step f).trans (by simp_rw [sum_fin0])
private lemma sum_fin2 (f : (Fin 2 → Bool) → ℝ) : (∑ ω, f ω) = ∑ a, ∑ b, f ![a, b] :=
  (sum_fin_step f).trans (by simp_rw [sum_fin1])
private lemma sum_fin3 (f : (Fin 3 → Bool) → ℝ) : (∑ ω, f ω) = ∑ a, ∑ b, ∑ c, f ![a, b, c] :=
  (sum_fin_step f).trans (by simp_rw [sum_fin2])
private lemma sum_fin4 (f : (Fin 4 → Bool) → ℝ) :
    (∑ ω, f ω) = ∑ a, ∑ b, ∑ c, ∑ d, f ![a, b, c, d] :=
  (sum_fin_step f).trans (by simp_rw [sum_fin3])
private lemma sum_fin5 (f : (Fin 5 → Bool) → ℝ) :
    (∑ ω, f ω) = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e', f ![a, b, c, d, e'] :=
  (sum_fin_step f).trans (by simp_rw [sum_fin4])

private lemma not_doFree_of_core {V : Type*} {P_cand : FTCG V → Prop} {x y : V} {t : ℤ} {γ : ℕ}
    {Gf₁ Gf₂ : FTCG V} (hGf₁ : P_cand Gf₁) (hGf₂ : P_cand Gf₂) {k : ℕ} (v : Fin k → V × ℤ)
    (hv : Injective v) (i₀ j₀ : Fin k) (hi₀ : v i₀ = (x, t - (γ : ℤ))) (hj₀ : v j₀ = (y, t))
    (pa₁ pa₂ : Fin k → Option (Fin k))
    (hpa₁ : ∀ i j, pa₁ i = some j → Gf₁.graph.Adj (v j) (v i))
    (hpa₂ : ∀ i j, pa₂ i = some j → Gf₂.graph.Adj (v j) (v i))
    (heq : ∀ ω, coreJoint pa₁ ω = coreJoint pa₂ ω)
    (hne : (∑ ω : Fin k → Bool, if ω j₀ = true then coreDoJoint pa₁ i₀ true ω else 0) ≠
      (∑ ω : Fin k → Bool, if ω j₀ = true then coreDoJoint pa₂ i₀ true ω else 0)) :
    ¬ IsDoFreeIdentifiable.{0} P_cand x y t γ := by
  classical
  let ι : Fin k ↪ V × ℤ := ⟨v, hv⟩
  refine not_isDoFreeIdentifiable_of_equal_joint hGf₁ hGf₂ fun R _ _ ↦ ?_
  let S := R ∪ Finset.image ι Finset.univ
  have hι : ∀ i, ι i ∈ S := fun i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨true, true, S, Finset.subset_union_left, coreCPT Gf₁.graph S ι pa₁,
    coreCPT Gf₂.graph S ι pa₂, isCondProbTableFamily_coreCPT _ _ _ _,
    isCondProbTableFamily_coreCPT _ _ _ _, bayesianJointDist_coreCPT_pos ι pa₁,
    bayesianJointDist_coreCPT_pos ι pa₂, funext fun ω ↦ ?_, fun hxS hyS ↦ ?_⟩
  · rw [bayesianJointDist_coreCPT ι hι pa₁ hpa₁, bayesianJointDist_coreCPT ι hι pa₂ hpa₂, heq]
  · rw [show (⟨(x, t - (γ : ℤ)), hxS⟩ : S) = ⟨ι i₀, hι i₀⟩ from Subtype.ext hi₀.symm,
      show (⟨(y, t), hyS⟩ : S) = ⟨ι j₀, hι j₀⟩ from Subtype.ext hj₀.symm,
      cylinderMarginal_proj_fin ι hι _ _ (interventionalJointDist_coreCPT ι hι pa₁ hpa₁ i₀ true),
      cylinderMarginal_proj_fin ι hι _ _ (interventionalJointDist_coreCPT ι hι pa₂ hpa₂ i₀ true)]
    exact hne

private noncomputable def zSplit {U : Type*} [DecidableEq U] {S : Finset U} {k m : ℕ}
    (ι : Fin k ↪ U) (hι : ∀ i, ι i ∈ S) {u : Fin m → Fin k} (hu : Injective u) {Z : Finset U}
    (hZ : ∀ i, ι i ∈ Z ↔ i ∈ Set.range u)
    (hcZ : ∀ c : {s : S // s.1 ∉ Set.range ι}, c.1.1 ∈ Z) :
    ↥(Subtype.val ⁻¹' (Z : Set U) : Set S) ≃ Fin m ⊕ {s : S // s.1 ∉ Set.range ι} := by
  classical
  exact
    { toFun := fun w ↦ if h : ∃ r : Fin m, ι (u r) = w.1.1 then .inl h.choose else .inr ⟨w.1,
        fun ⟨i, hi⟩ ↦ h (by obtain ⟨r, hr⟩ := (hZ i).mp (hi ▸ w.2); exact ⟨r, hr ▸ hi⟩)⟩
      invFun := Sum.elim (fun r ↦ ⟨⟨ι (u r), hι (u r)⟩, (hZ (u r)).mpr ⟨r, rfl⟩⟩)
        (fun c ↦ ⟨c.1, hcZ c⟩)
      left_inv := fun w ↦ by
        dsimp only; split_ifs with h
        exacts [Subtype.ext (Subtype.ext h.choose_spec), Subtype.ext rfl]
      right_inv := fun x ↦ by
        rcases x with r | c <;> dsimp only <;> split_ifs with h
        exacts [congrArg Sum.inl (hu (ι.injective h.choose_spec)), (h ⟨r, rfl⟩).elim,
          (c.2 ⟨u h.choose, h.choose_spec⟩).elim, rfl] }

private lemma sum_proj_fix {U : Type*} [DecidableEq U] {S : Finset U} {k : ℕ} (ι : Fin k ↪ U)
    (hι : ∀ i, ι i ∈ S) (pa : Fin k → Option (Fin k)) (B : (S → Bool) → ℝ)
    (hB : ∀ ω, B ω = coreJoint pa (fun i ↦ ω ⟨ι i, hι i⟩) *
      ∏ _ : {s : S // s.1 ∉ Set.range ι}, (1 / 2 : ℝ))
    {iF : Fintype (S → Bool)} (gS : (S → Bool) → ℝ)
    {iβ : Fintype (Fin k → Bool)} (gK : (Fin k → Bool) → ℝ)
    (P : (S → Bool) → Prop) (R : (Fin k → Bool) → Prop)
    (y₀ : {s : S // s.1 ∉ Set.range ι} → Bool)
    (hgS : ∀ ω, (P ω → gS ω = B ω) ∧ (¬ P ω → gS ω = 0))
    (hgK : ∀ τ, (R τ → gK τ = coreJoint pa τ) ∧ (¬ R τ → gK τ = 0))
    (hP : ∀ ω, P ω ↔ R (fun i ↦ ω ⟨ι i, hι i⟩) ∧ (fun c' ↦ ω c'.1) = y₀) :
    (@Finset.sum (S → Bool) ℝ _ (@Finset.univ (S → Bool) iF) gS) =
      (@Finset.sum (Fin k → Bool) ℝ _ (@Finset.univ (Fin k → Bool) iβ) gK) *
        ∏ _ : {s : S // s.1 ∉ Set.range ι}, (1 / 2 : ℝ) := by
  classical
  have hs1 : (@Finset.sum (S → Bool) ℝ _ (@Finset.univ (S → Bool) iF) gS) =
      (@Finset.sum (S → Bool) ℝ _ (@Finset.univ (S → Bool) Pi.instFintype) fun ω ↦
        if R (fun i ↦ ω ⟨ι i, hι i⟩) ∧ (fun c' ↦ ω c'.1) = y₀ then B ω else 0) :=
    (fintype_sum_eq iF Pi.instFintype gS).trans (Finset.sum_congr rfl fun ω _ ↦ by
      by_cases h : P ω
      · rw [(hgS ω).1 h, ite_eq_left ((hP ω).mp h)]
      · rw [(hgS ω).2 h, ite_eq_right (fun h' ↦ h ((hP ω).mpr h'))])
  have hs2 := sum_proj_split (iF := Pi.instFintype) (dP := fun _ ↦ instDecidableAnd) ι hι R
    (fun y ↦ y = y₀) (coreJoint pa) (∏ _ : {s : S // s.1 ∉ Set.range ι}, (1 / 2 : ℝ)) B hB
    fun _ ↦ Iff.rfl
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs2
  have hs3 : (@Finset.sum (Fin k → Bool) ℝ _ (@Finset.univ (Fin k → Bool) Pi.instFintype)
        fun τ ↦ if R τ then coreJoint pa τ else 0) =
      @Finset.sum (Fin k → Bool) ℝ _ (@Finset.univ (Fin k → Bool) iβ) gK :=
    (fintype_sum_eq Pi.instFintype iβ _).trans (Finset.sum_congr rfl fun τ _ ↦ by
      by_cases h : R τ
      · rw [(hgK τ).1 h, ite_eq_left h]
      · rw [(hgK τ).2 h, ite_eq_right h])
  exact hs1.trans (hs2.trans (congrArg (· * _) hs3))

private lemma div_mul_scale {a₁ a₂ a₃ b₁ b₂ b₃ c : ℝ} (hc : c ≠ 0)
    (h₁ : a₁ = b₁ * c) (h₂ : a₂ = b₂ * c) (h₃ : a₃ = b₃ * c) :
    (a₁ / a₂) * a₃ = ((b₁ / b₂) * b₃) * c := by
  rw [h₁, h₂, h₃, mul_div_mul_right _ _ hc, mul_assoc]

private lemma backdoor_proj_eq {U : Type*} [DecidableEq U] {S : Finset U} {k : ℕ} (ι : Fin k ↪ U)
    (hι : ∀ i, ι i ∈ S) (pa : Fin k → Option (Fin k)) {m : ℕ} (u : Fin m → Fin k)
    (hu : Injective u) {Z : Finset U} (hZ : ∀ i, ι i ∈ Z ↔ i ∈ Set.range u)
    (hcZ : ∀ c : {s : S // s.1 ∉ Set.range ι}, c.1.1 ∈ Z) (i₀ j₀ : Fin k) (B : (S → Bool) → ℝ)
    (hB : ∀ ω, B ω = coreJoint pa (fun i ↦ ω ⟨ι i, hι i⟩) *
      ∏ _ : {s : S // s.1 ∉ Set.range ι}, (1 / 2 : ℝ)) :
    backdoorAdjustmentSum B ⟨ι i₀, hι i₀⟩ true ⟨ι j₀, hι j₀⟩ true (Subtype.val ⁻¹' ↑Z) =
      ∑ c : Fin m → Bool,
        ((∑ ω : Fin k → Bool, if ω i₀ = true ∧ ω j₀ = true ∧ ∀ r, ω (u r) = c r then
            coreJoint pa ω else 0) /
          (∑ ω : Fin k → Bool, if ω i₀ = true ∧ ∀ r, ω (u r) = c r then
            coreJoint pa ω else 0)) *
          (∑ ω : Fin k → Bool, if ∀ r, ω (u r) = c r then coreJoint pa ω else 0) := by
  classical
  let ZT : Set S := Subtype.val ⁻¹' (Z : Set U); let C := {s : S // s.1 ∉ Set.range ι}
  let ctz : ℝ := ∏ _ : C, (1 / 2 : ℝ)
  let eZ := (Equiv.arrowCongr (zSplit ι hι hu hZ hcZ) (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ Bool)
  have hctz : ctz ≠ 0 := (Finset.prod_pos fun _ _ ↦ by norm_num).ne'
  have hsp (z : ↥ZT → Bool) (ω : S → Bool) : (∀ w : ↥ZT, ω w.1 = z w) ↔
      (∀ r : Fin m, ω ⟨ι (u r), hι (u r)⟩ = (eZ z).1 r) ∧ (fun c' : C ↦ ω c'.1) = (eZ z).2 :=
    ⟨fun h ↦ ⟨fun r ↦ h ⟨⟨ι (u r), hι (u r)⟩, (hZ (u r)).mpr ⟨r, rfl⟩⟩,
        funext fun c ↦ h ⟨c.1, hcZ c⟩⟩,
      fun ⟨h1, h2⟩ ⟨⟨s, hsS⟩, hsZ⟩ ↦ by
        by_cases h : ∃ i, ι i = s
        · obtain ⟨i, rfl⟩ := h; obtain ⟨r, rfl⟩ := (hZ i).mp hsZ; exact h1 r
        · exact congrFun h2 ⟨⟨s, hsS⟩, fun ⟨i, hi⟩ ↦ h ⟨i, hi⟩⟩⟩
  let g₁ (q : Fin m → Bool) : ℝ :=
    ((∑ τ : Fin k → Bool, if τ i₀ = true ∧ τ j₀ = true ∧ ∀ r, τ (u r) = q r then
        coreJoint pa τ else 0) /
      (∑ τ : Fin k → Bool, if τ i₀ = true ∧ ∀ r, τ (u r) = q r then coreJoint pa τ else 0)) *
      (∑ τ : Fin k → Bool, if ∀ r, τ (u r) = q r then coreJoint pa τ else 0)
  rw [backdoorAdjustmentSum_eq]
  refine (sum_equiv_any eZ _ (fun p ↦ g₁ p.1 * ctz) fun z ↦ ?_).trans ?_
  · dsimp only [g₁]
    refine div_mul_scale hctz ?_ ?_ ?_
    · exact sum_proj_fix ι hι pa B hB _ _
        (fun ω ↦ ω ⟨ι i₀, hι i₀⟩ = true ∧ ω ⟨ι j₀, hι j₀⟩ = true ∧ ∀ w : ↥ZT, ω w.1 = z w)
        (fun τ ↦ τ i₀ = true ∧ τ j₀ = true ∧ ∀ r, τ (u r) = (eZ z).1 r) (eZ z).2
        (fun ω ↦ ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩)
        (fun τ ↦ ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩)
        fun ω ↦ by simp only [hsp z ω, and_assoc]; rfl
    · exact sum_proj_fix ι hι pa B hB _ _
        (fun ω ↦ ω ⟨ι i₀, hι i₀⟩ = true ∧ ∀ w : ↥ZT, ω w.1 = z w)
        (fun τ ↦ τ i₀ = true ∧ ∀ r, τ (u r) = (eZ z).1 r) (eZ z).2
        (fun ω ↦ ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩)
        (fun τ ↦ ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩)
        fun ω ↦ by simp only [hsp z ω, and_assoc]; rfl
    · exact sum_proj_fix ι hι pa B hB _ _ (fun ω ↦ ∀ w : ↥ZT, ω w.1 = z w)
        (fun τ ↦ ∀ r, τ (u r) = (eZ z).1 r) (eZ z).2
        (fun ω ↦ ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩)
        (fun τ ↦ ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩)
        (hsp z)
  · rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun p₁ _ ↦ ?_).trans (fintype_sum_eq _ _ _)
    change (∑ _ : C → Bool, g₁ p₁ * ctz) = g₁ p₁
    rw [← Finset.mul_sum, sum_const_half_eq_one C, mul_one]

private lemma val_adj_core_eq {V : Type*} {P_cand : FTCG V → Prop} {x y : V}
    {t : ℤ} {γ : ℕ} {Z : Finset (V × ℤ)} (hval : IsValidAdjustmentSetOver.{0} P_cand x y t γ Z)
    {Gf : FTCG V} (hGf : P_cand Gf) {k : ℕ} (v : Fin k → V × ℤ) (hv : Injective v)
    (i₀ j₀ : Fin k) (hi₀ : v i₀ = (x, t - (γ : ℤ))) (hj₀ : v j₀ = (y, t))
    (pa : Fin k → Option (Fin k)) (hpa : ∀ i j, pa i = some j → Gf.graph.Adj (v j) (v i))
    {m : ℕ} (u : Fin m → Fin k) (hu : Injective u) (hZ : ∀ i, v i ∈ Z ↔ i ∈ Set.range u) :
    (∑ ω : Fin k → Bool, if ω j₀ = true then coreDoJoint pa i₀ true ω else 0) =
      ∑ c : Fin m → Bool,
        ((∑ ω : Fin k → Bool, if ω i₀ = true ∧ ω j₀ = true ∧ ∀ r : Fin m, ω (u r) = c r then
            coreJoint pa ω else 0) /
          (∑ ω : Fin k → Bool, if ω i₀ = true ∧ ∀ r : Fin m, ω (u r) = c r then
            coreJoint pa ω else 0)) *
          (∑ ω : Fin k → Bool, if ∀ r : Fin m, ω (u r) = c r then coreJoint pa ω else 0) := by
  classical
  let ι : Fin k ↪ V × ℤ := ⟨v, hv⟩; rw [isValidAdjustmentSetOver_def] at hval
  let S := Z ∪ Finset.image ι Finset.univ
  have hι : ∀ i, ι i ∈ S := fun i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hxS : (x, t - (γ : ℤ)) ∈ S := hi₀ ▸ hι i₀; have hyS : (y, t) ∈ S := hj₀ ▸ hι j₀
  have heq := hval (fun _ ↦ Bool) true true S hxS hyS (fun _ hz ↦ Finset.mem_union_left _ hz) Gf hGf
    (coreCPT Gf.graph S ι pa) (isCondProbTableFamily_coreCPT _ _ _ _)
    (bayesianJointDist_coreCPT_pos ι pa) hxS hyS
  rw [show (⟨(x, t - (γ : ℤ)), hxS⟩ : S) = ⟨ι i₀, hι i₀⟩ from Subtype.ext hi₀.symm,
    show (⟨(y, t), hyS⟩ : S) = ⟨ι j₀, hι j₀⟩ from Subtype.ext hj₀.symm,
    cylinderMarginal_proj_fin ι hι _ _ (interventionalJointDist_coreCPT ι hι pa hpa i₀ true)] at heq
  refine heq.trans (backdoor_proj_eq ι hι pa u hu hZ
    (fun c ↦ (Finset.mem_union.mp c.1.2).resolve_right
      fun h ↦ by rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact c.2 ⟨i, hi⟩) i₀ j₀ _
    (bayesianJointDist_coreCPT ι hι pa hpa))

private lemma core3_pair_not_doFree {V : Type*} {P_cand : FTCG V → Prop} {x y : V} {t : ℤ}
    {γ : ℕ} {Gf₁ Gf₂ : FTCG V} (hGf₁ : P_cand Gf₁) (hGf₂ : P_cand Gf₂) (m : V × ℤ)
    (hm : m ≠ (x, t - (γ : ℤ))) (hmy : m ≠ (y, t)) (hxy : (x, t - (γ : ℤ)) ≠ (y, t))
    (hmx : Gf₁.graph.Adj m (x, t - (γ : ℤ))) (hmy1 : Gf₁.graph.Adj m (y, t))
    (hxm : Gf₂.graph.Adj (x, t - (γ : ℤ)) m) (hmy2 : Gf₂.graph.Adj m (y, t)) :
    ¬ IsDoFreeIdentifiable.{0} P_cand x y t γ :=
  not_doFree_of_core hGf₁ hGf₂ ![(x, t - (γ : ℤ)), m, (y, t)] (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]) 0 2 rfl rfl
    ![some 1, none, some 1] ![none, some 0, some 1]
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> cases hij; exacts [hmx, hmy1])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> cases hij; exacts [hxm, hmy2])
    (fun ω ↦ by
      simp only [coreJoint, Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, pairProb_symm (ω 1) (ω 0)]; ring)
    (by
      simp only [sum_fin3, coreDoJoint, Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fintype.sum_bool, Bool.true_eq_false,
        Bool.false_eq_true, ↓reduceIte, pairProb]; norm_num)

private lemma ambig_no_bd_3 {V : Type*} {Gs : Digraph V} {γmax : ℕ} {Gf₁ Gf₂ : FTCG V}
    (hc₁ : IsCandidateFTCGOfSCG Gs γmax Gf₁) (hc₂ : IsCandidateFTCGOfSCG Gs γmax Gf₂)
    {x y : V} {t : ℤ} {γ : ℕ} (m : V × ℤ) (hm : m ≠ (x, t - (γ : ℤ)))
    (hmx : Gf₁.graph.Adj m (x, t - (γ : ℤ))) (hmy : Gf₁.graph.Adj m (y, t))
    (hdm : m ∈ Gf₂.graph.descendantSet {(x, t - (γ : ℤ))})
    (hdy : (y, t) ∈ Gf₁.graph.descendantSet {(x, t - (γ : ℤ))})
    (hnd : [(x, t - (γ : ℤ)), m, (y, t)].Nodup) : IsAmbiguousVertex Gs γmax x y t γ m ∧
      ¬ ∃ Z : Set (V × ℤ), IsBackdoorOverCandidates (IsCandidateFTCGOfSCG Gs γmax) x y t γ Z := by
  let x₀ := (x, t - (γ : ℤ)); have hm' : m ∉ ({x₀} : Set (V × ℤ)) := hm
  let w : (Gf₁.graph.deleteOutEdges {x₀}).SignedWalk x₀ (y, t) :=
    .consBwd ((Gf₁.graph.deleteOutEdges_adj {x₀} m x₀).mpr ⟨hm', hmx⟩)
      (.consFwd ((Gf₁.graph.deleteOutEdges_adj {x₀} m (y, t)).mpr ⟨hm', hmy⟩) .nil)
  let w₀ : Gf₁.graph.SignedWalk x₀ (y, t) := .consBwd hmx (.consFwd hmy .nil)
  have hxy : x₀ ≠ (y, t) := fun h ↦ by
    have h' := hnd; simp only [List.nodup_cons, List.mem_cons, not_or] at h'; exact h'.1.2.1 h
  refine ⟨isAmbiguousVertex_iff.mpr ⟨⟨Gf₁, w₀.support, hc₁,
      (isBackdoorPath_of_nodup_signedWalk_deleteOutEdges hxy w hnd).2,
      isSigmaActiveEmpty_of_nodup_isActive_empty w₀ (by dsimp only [w₀]; simp),
      by dsimp only [w₀]; simp⟩, Gf₂, hc₂, hdm⟩,
    fun ⟨_, hZ⟩ ↦ not_isBackdoorOverCandidates_of_two_candidates hc₁ hc₂ w
      (by dsimp only [w]; simp) (fun v hv ↦ ?_) hZ⟩
  simp only [w, Digraph.SignedWalk.support_consBwd, Digraph.SignedWalk.support_consFwd,
    Digraph.SignedWalk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl; exacts [.inl ⟨x₀, rfl, .refl⟩, .inr hdm, .inl hdy]

private lemma ambig_no_bd_4 {V : Type*} {Gs : Digraph V} {γmax : ℕ} {Gf₁ Gf₂ : FTCG V}
    (hc₁ : IsCandidateFTCGOfSCG Gs γmax Gf₁) (hc₂ : IsCandidateFTCGOfSCG Gs γmax Gf₂)
    {x y : V} {t : ℤ} {γ : ℕ} (m n : V × ℤ) (hm : m ≠ (x, t - (γ : ℤ)))
    (hn : n ≠ (x, t - (γ : ℤ))) (hmx : Gf₁.graph.Adj m (x, t - (γ : ℤ))) (hmn : Gf₁.graph.Adj m n)
    (hny : Gf₁.graph.Adj n (y, t)) (hdm : m ∈ Gf₂.graph.descendantSet {(x, t - (γ : ℤ))})
    (hdn : n ∈ Gf₁.graph.descendantSet {(x, t - (γ : ℤ))})
    (hdy : (y, t) ∈ Gf₁.graph.descendantSet {(x, t - (γ : ℤ))})
    (hnd : [(x, t - (γ : ℤ)), m, n, (y, t)].Nodup) :
    (IsAmbiguousVertex Gs γmax x y t γ m ∧ IsAmbiguousVertex Gs γmax x y t γ n) ∧
      ¬ ∃ Z : Set (V × ℤ), IsBackdoorOverCandidates (IsCandidateFTCGOfSCG Gs γmax) x y t γ Z := by
  let x₀ := (x, t - (γ : ℤ))
  have hm' : m ∉ ({x₀} : Set (V × ℤ)) := hm; have hn' : n ∉ ({x₀} : Set (V × ℤ)) := hn
  let w : (Gf₁.graph.deleteOutEdges {x₀}).SignedWalk x₀ (y, t) :=
    .consBwd ((Gf₁.graph.deleteOutEdges_adj {x₀} m x₀).mpr ⟨hm', hmx⟩)
      (.consFwd ((Gf₁.graph.deleteOutEdges_adj {x₀} m n).mpr ⟨hm', hmn⟩)
        (.consFwd ((Gf₁.graph.deleteOutEdges_adj {x₀} n (y, t)).mpr ⟨hn', hny⟩) .nil))
  let w₀ : Gf₁.graph.SignedWalk x₀ (y, t) := .consBwd hmx (.consFwd hmn (.consFwd hny .nil))
  have hxy : x₀ ≠ (y, t) := fun h ↦ by
    have h' := hnd; simp only [List.nodup_cons, List.mem_cons, not_or] at h'; exact h'.1.2.2.1 h
  have hbd := (isBackdoorPath_of_nodup_signedWalk_deleteOutEdges hxy w hnd).2
  have hsa := isSigmaActiveEmpty_of_nodup_isActive_empty w₀ (by dsimp only [w₀]; simp)
  refine ⟨⟨isAmbiguousVertex_iff.mpr ⟨⟨Gf₁, w₀.support, hc₁, hbd, hsa, by dsimp only [w₀]; simp⟩,
        Gf₂, hc₂, hdm⟩, isAmbiguousVertex_iff.mpr
      ⟨⟨Gf₁, w₀.support, hc₁, hbd, hsa, by dsimp only [w₀]; simp⟩, Gf₁, hc₁, hdn⟩⟩,
    fun ⟨_, hZ⟩ ↦ not_isBackdoorOverCandidates_of_two_candidates hc₁ hc₂ w
      (by dsimp only [w]; simp) (fun v hv ↦ ?_) hZ⟩
  simp only [w, Digraph.SignedWalk.support_consBwd, Digraph.SignedWalk.support_consFwd,
    Digraph.SignedWalk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl; exacts [.inl ⟨x₀, rfl, .refl⟩, .inr hdm, .inl hdn,
    .inl hdy]

end Helpers

/-! ### Section 2: Non-Injectivity of ESCG and SCG Abstractions -/
section FigureZero

/-- First three-series FTCG witness (`0 = X`, `1 = Y`, `2 = Z`, `maxLag = 2`). -/
def fig0FTCG1 : FTCG (Fin 3) := mkFTCG ![1, 2, 0] 2
  (fun u v d ↦ (d = 0 ∧ ((u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 0))) ∨ (d = 1 ∧ ((u = 0 ∧ v = 1) ∨
    (u = 0 ∧ v = 0) ∨ (u = 2 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2))))
  (by rintro u v d (⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;> decide)
/-- Adjacency characterization for `fig0FTCG1`. -/
@[simp, grind =] theorem fig0FTCG1_adj (a b : Fin 3 × ℤ) : fig0FTCG1.graph.Adj a b ↔
    (b.2 = a.2 ∧ ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 2 ∧ b.1 = 0))) ∨ (b.2 = a.2 + 1 ∧ ((a.1 = 0 ∧
      b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 0) ∨ (a.1 = 2 ∧ b.1 = 2) ∨ (a.1 = 2 ∧ b.1 = 0) ∨
      (a.1 = 0 ∧ b.1 = 2))) := by
  simp only [fig0FTCG1, mkFTCG, sub_eq_iff_eq_add, zero_add, add_comm 1 a.2]
/-- Maximal lag of `fig0FTCG1` is `2`. -/
@[simp, grind =] theorem fig0FTCG1_maxLag : fig0FTCG1.maxLag = 2 := by rfl

/-- Second three-series FTCG witness (`0 = X`, `1 = Y`, `2 = Z`, `maxLag = 2`). -/
def fig0FTCG2 : FTCG (Fin 3) := mkFTCG ![0, 1, 1] 2
  (fun u v d ↦ (d = 0 ∧ ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2))) ∨ (d = 1 ∧ ((u = 0 ∧ v = 1) ∨
    (u = 0 ∧ v = 0) ∨ (u = 2 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2))))
  (by rintro u v d (⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;> decide)
/-- Adjacency characterization for `fig0FTCG2`. -/
@[simp, grind =] theorem fig0FTCG2_adj (a b : Fin 3 × ℤ) : fig0FTCG2.graph.Adj a b ↔
    (b.2 = a.2 ∧ ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 2))) ∨ (b.2 = a.2 + 1 ∧ ((a.1 = 0 ∧
      b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 0) ∨ (a.1 = 2 ∧ b.1 = 2) ∨ (a.1 = 2 ∧ b.1 = 0) ∨
      (a.1 = 0 ∧ b.1 = 2))) := by
  simp only [fig0FTCG2, mkFTCG, sub_eq_iff_eq_add, zero_add, add_comm 1 a.2]
/-- Maximal lag of `fig0FTCG2` is `2`. -/
@[simp, grind =] theorem fig0FTCG2_maxLag : fig0FTCG2.maxLag = 2 := by rfl

/-- Third three-series FTCG witness (`0 = X`, `1 = Y`, `2 = Z`, `maxLag = 2`, lag-`2` `Z → X`). -/
def fig0FTCG3 : FTCG (Fin 3) := mkFTCG ![0, 2, 1] 2
  (fun u v d ↦ (d = 0 ∧ u = 0 ∧ v = 2) ∨ (d = 1 ∧ ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 0) ∨
    (u = 2 ∧ v = 2))) ∨ (d = 2 ∧ u = 2 ∧ v = 0))
  (by rintro u v d (⟨rfl, rfl, rfl⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, rfl, rfl⟩) <;> decide)
/-- Adjacency characterization for `fig0FTCG3`. -/
@[simp, grind =] theorem fig0FTCG3_adj (a b : Fin 3 × ℤ) : fig0FTCG3.graph.Adj a b ↔
    (b.2 = a.2 ∧ a.1 = 0 ∧ b.1 = 2) ∨ (b.2 = a.2 + 1 ∧ ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 0)
      ∨ (a.1 = 2 ∧ b.1 = 2))) ∨ (b.2 = a.2 + 2 ∧ a.1 = 2 ∧ b.1 = 0) := by
  simp only [fig0FTCG3, mkFTCG, sub_eq_iff_eq_add, zero_add, add_comm 1 a.2, add_comm 2 a.2]
/-- Maximal lag of `fig0FTCG3` is `2`. -/
@[simp, grind =] theorem fig0FTCG3_maxLag : fig0FTCG3.maxLag = 2 := by rfl

/-- First extended summary causal graph (`derivedESCG fig0FTCG1`). -/
def fig0ESCG1 : Digraph (Fin 3 × Bool) where Adj a b :=
  (a.2 = true ∧ b.2 = true ∧ ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 2 ∧ b.1 = 0))) ∨ (a.2 = false ∧
    b.2 = true ∧ ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 0) ∨ (a.1 = 2 ∧ b.1 = 2) ∨
      (a.1 = 2 ∧ b.1 = 0) ∨ (a.1 = 0 ∧ b.1 = 2)))
/-- Adjacency characterization for `fig0ESCG1`. -/
@[simp, grind =] theorem fig0ESCG1_adj (a b : Fin 3 × Bool) : fig0ESCG1.Adj a b ↔
    (a.2 = true ∧ b.2 = true ∧ ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 2 ∧ b.1 = 0))) ∨ (a.2 = false ∧
      b.2 = true ∧ ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 0) ∨ (a.1 = 2 ∧ b.1 = 2) ∨
        (a.1 = 2 ∧ b.1 = 0) ∨ (a.1 = 0 ∧ b.1 = 2))) := .rfl

/-- Second extended summary causal graph (`derivedESCG fig0FTCG2`). -/
def fig0ESCG2 : Digraph (Fin 3 × Bool) where Adj a b :=
  (a.2 = true ∧ b.2 = true ∧ ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 2))) ∨ (a.2 = false ∧
    b.2 = true ∧ ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 0) ∨ (a.1 = 2 ∧ b.1 = 2) ∨
      (a.1 = 2 ∧ b.1 = 0) ∨ (a.1 = 0 ∧ b.1 = 2)))
/-- Adjacency characterization for `fig0ESCG2`. -/
@[simp, grind =] theorem fig0ESCG2_adj (a b : Fin 3 × Bool) : fig0ESCG2.Adj a b ↔
    (a.2 = true ∧ b.2 = true ∧ ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 2))) ∨ (a.2 = false ∧
      b.2 = true ∧ ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 0) ∨ (a.1 = 2 ∧ b.1 = 2) ∨
        (a.1 = 2 ∧ b.1 = 0) ∨ (a.1 = 0 ∧ b.1 = 2))) := .rfl

/-- Third extended summary causal graph (`derivedESCG fig0FTCG3`). -/
def fig0ESCG3 : Digraph (Fin 3 × Bool) where Adj a b :=
  (a.2 = true ∧ b.2 = true ∧ a.1 = 0 ∧ b.1 = 2) ∨ (a.2 = false ∧ b.2 = true ∧
    ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 0) ∨ (a.1 = 2 ∧ b.1 = 2) ∨ (a.1 = 2 ∧ b.1 = 0)))
/-- Adjacency characterization for `fig0ESCG3`. -/
@[simp, grind =] theorem fig0ESCG3_adj (a b : Fin 3 × Bool) : fig0ESCG3.Adj a b ↔
    (a.2 = true ∧ b.2 = true ∧ a.1 = 0 ∧ b.1 = 2) ∨ (a.2 = false ∧ b.2 = true ∧ ((a.1 = 0 ∧
      b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 0) ∨ (a.1 = 2 ∧ b.1 = 2) ∨ (a.1 = 2 ∧ b.1 = 0))) := .rfl

/-- Shared summary causal graph for the non-injectivity witnesses (`0 = X`, `1 = Y`, `2 = Z`). -/
def fig0SCG : Digraph (Fin 3) where Adj u v :=
  (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 0) ∨ (u = 2 ∧ v = 2)
/-- Adjacency characterization for `fig0SCG`. -/
@[simp, grind =] theorem fig0SCG_adj (u v : Fin 3) : fig0SCG.Adj u v ↔ (u = 0 ∧ v = 1) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 0) ∨ (u = 2 ∧ v = 2) := .rfl

/-- Non-injectivity properties of `fig0FTCG1..3`, `fig0ESCG1..3`, and `fig0SCG` (`derivedESCG`,
distinctness, candidate FTCGs, acyclicity, and cycle through `0`). -/
theorem fig0_properties :
    derivedESCG fig0FTCG1 = fig0ESCG1 ∧ derivedESCG fig0FTCG2 = fig0ESCG2 ∧
      derivedESCG fig0FTCG3 = fig0ESCG3 ∧ fig0ESCG1 ≠ fig0ESCG2 ∧ fig0ESCG1 ≠ fig0ESCG3 ∧
      IsCandidateFTCGOfSCG fig0SCG 2 fig0FTCG1 ∧ IsCandidateFTCGOfSCG fig0SCG 2 fig0FTCG2 ∧
      IsCandidateFTCGOfSCG fig0SCG 2 fig0FTCG3 ∧ fig0FTCG1.graph.IsAcyclic ∧
      HasCycleGtThrough fig0SCG 0 :=
  ⟨escg_of_adj fig0FTCG1_maxLag (by simp only [fig0ESCG1_adj, fig0FTCG1_adj]; decide)
      (by simp only [fig0ESCG1_adj, fig0FTCG1_adj]; decide) (by simp only [fig0ESCG1_adj]; decide),
    escg_of_adj fig0FTCG2_maxLag (by simp only [fig0ESCG2_adj, fig0FTCG2_adj]; decide)
      (by simp only [fig0ESCG2_adj, fig0FTCG2_adj]; decide) (by simp only [fig0ESCG2_adj]; decide),
    escg_of_adj fig0FTCG3_maxLag (by simp only [fig0ESCG3_adj, fig0FTCG3_adj]; decide)
      (by simp only [fig0ESCG3_adj, fig0FTCG3_adj]; decide) (by simp only [fig0ESCG3_adj]; decide),
    fun h ↦ (by simp : ¬ fig0ESCG2.Adj (2, true) (0, true))
      (h ▸ (by simp : fig0ESCG1.Adj (2, true) (0, true))),
    fun h ↦ (by simp : ¬ fig0ESCG3.Adj (0, true) (1, true))
      (h ▸ (by simp : fig0ESCG1.Adj (0, true) (1, true))),
    cand_of_step fig0SCG fig0FTCG1_maxLag (by simp only [fig0SCG_adj, fig0FTCG1_adj]; decide),
    cand_of_step fig0SCG fig0FTCG2_maxLag (by simp only [fig0SCG_adj, fig0FTCG2_adj]; decide),
    cand_of_step fig0SCG fig0FTCG3_maxLag (by simp only [fig0SCG_adj, fig0FTCG3_adj]; decide),
    fig0FTCG1.acyclic, hasCycleGtThrough_iff.mpr ⟨[0, 2], isDirectedCycleThrough_iff.mpr
      ⟨Digraph.isDirectedCycle_iff.mpr ⟨by decide, by decide,
        List.isChain_cons_cons.mpr ⟨by simp, List.isChain_singleton 2⟩, by simp⟩,
      List.mem_cons_self⟩, le_rfl⟩⟩

end FigureZero

/-! ### Section 3: Non-Identifiable Cyclic Confounding Example (`3` Series) -/
section ExampleOne

/-- Three-vertex SCG violating the non-cyclic SCG condition (`0 = X`, `1 = Y`, `2 = Z`). -/
def fig1SCG : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1)
/-- Adjacency characterization for `fig1SCG`. -/
@[simp, grind =] theorem fig1SCG_adj (u v : Fin 3) : fig1SCG.Adj u v ↔
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1) := .rfl
/-- First candidate FTCG for `fig1SCG` (`maxLag = 1`). -/
def fig1FTCG1 : FTCG (Fin 3) := mkFTCG1 ![1, 2, 0] (fun u v ↦ u = 2 ∧ v = 0)
  (fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 0 ∧ v = 1)) (by decide)
/-- Adjacency characterization for `fig1FTCG1`. -/
@[simp, grind =] theorem fig1FTCG1_adj (a b : Fin 3 × ℤ) : fig1FTCG1.graph.Adj a b ↔
    (b.2 = a.2 ∧ a.1 = 2 ∧ b.1 = 0) ∨ (b.2 = a.2 + 1 ∧ ((a.1 = 0 ∧ b.1 = 2) ∨
      (a.1 = 2 ∧ b.1 = 1) ∨ (a.1 = 0 ∧ b.1 = 1))) := mkFTCG1_adj ..
/-- Maximal lag of `fig1FTCG1` is `1`. -/
@[simp, grind =] theorem fig1FTCG1_maxLag : fig1FTCG1.maxLag = 1 := by rfl
/-- Second candidate FTCG for `fig1SCG` (`maxLag = 1`). -/
def fig1FTCG2 : FTCG (Fin 3) := mkFTCG1 ![0, 2, 1] (fun u v ↦ u = 0 ∧ v = 2)
  (fun u v ↦ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)) (by decide)
/-- Adjacency characterization for `fig1FTCG2`. -/
@[simp, grind =] theorem fig1FTCG2_adj (a b : Fin 3 × ℤ) : fig1FTCG2.graph.Adj a b ↔
    (b.2 = a.2 ∧ a.1 = 0 ∧ b.1 = 2) ∨ (b.2 = a.2 + 1 ∧ ((a.1 = 2 ∧ b.1 = 0) ∨
      (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 2 ∧ b.1 = 1))) := mkFTCG1_adj ..
/-- Maximal lag of `fig1FTCG2` is `1`. -/
@[simp, grind =] theorem fig1FTCG2_maxLag : fig1FTCG2.maxLag = 1 := by rfl

/-- Both `fig1FTCG1` and `fig1FTCG2` are candidate FTCGs of `(fig1SCG, 1)`. -/
theorem fig1_candidates :
    IsCandidateFTCGOfSCG fig1SCG 1 fig1FTCG1 ∧ IsCandidateFTCGOfSCG fig1SCG 1 fig1FTCG2 :=
  ⟨cand_of_step fig1SCG fig1FTCG1_maxLag (by simp only [fig1SCG_adj, fig1FTCG1_adj]; decide),
   cand_of_step fig1SCG fig1FTCG2_maxLag (by simp only [fig1SCG_adj, fig1FTCG2_adj]; decide)⟩

/-- `fig1SCG` violates the SCG non-cyclic condition for `P(y_t | do(x_{t-1}))`
(standard Lean axioms). -/
theorem fig1_not_identifiableCond :
    ¬ IsSCGIdentifiableCond fig1SCG (x := (0 : Fin 3)) (y := 1) (by decide) 1 := by
  rw [isSCGIdentifiableCond_iff]; rintro (hn | ⟨_, hnot⟩)
  · exact hn (mem_ancSet_iff.mpr (.single (by simp)))
  · exact hnot (.inl ⟨by decide, hasCycleGtThrough_iff.mpr ⟨[⟨0, by decide⟩, ⟨2, by decide⟩],
      isDirectedCycleThrough_iff.mpr ⟨Digraph.isDirectedCycle_iff.mpr ⟨by decide, by decide,
        List.isChain_cons_cons.mpr ⟨Digraph.induce_adj.mpr (by simp), List.isChain_singleton _⟩,
        Digraph.induce_adj.mpr (by simp)⟩, List.mem_cons_self⟩, le_rfl⟩⟩)

private lemma fig1_bd (t : ℤ) : IsAmbiguousVertex fig1SCG 1 0 1 t 1 (2, t - 1) ∧
    ¬ ∃ Z : Set (Fin 3 × ℤ),
      IsBackdoorOverCandidates (IsCandidateFTCGOfSCG fig1SCG 1) 0 1 t 1 Z :=
  ambig_no_bd_3 fig1_candidates.1 fig1_candidates.2 (2, t - 1) (by simp) (by simp) (by simp)
    ⟨(0, t - 1), rfl, .single (by simp)⟩ ⟨(0, t - 1), rfl, .single (by simp)⟩ (by simp)

/-- `(2, t - 1)` is an ambiguous vertex in `(fig1SCG, 1)` (standard Lean axioms). -/
theorem fig1_ambiguous_vertex (t : ℤ) :
    IsAmbiguousVertex fig1SCG 1 0 1 t 1 (2, t - 1) := (fig1_bd t).1
/-- No set `Z` satisfies `IsBackdoorOverCandidates` for `(fig1SCG, 1)` (standard Lean axioms). -/
theorem fig1_no_backdoor (t : ℤ) : ¬ ∃ Z : Set (Fin 3 × ℤ),
    IsBackdoorOverCandidates (IsCandidateFTCGOfSCG fig1SCG 1) 0 1 t 1 Z := (fig1_bd t).2
/-- `P(y_t | do(x_{t-1}))` is not do-free identifiable over `(fig1SCG, 1)`
(standard Lean axioms). -/
theorem fig1_not_doFreeIdentifiable (t : ℤ) :
    ¬ IsDoFreeIdentifiable.{0} (IsCandidateFTCGOfSCG fig1SCG 1) 0 1 t 1 :=
  core3_pair_not_doFree fig1_candidates.1 fig1_candidates.2 (2, t - 1) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp)
/-- No finite valid adjustment set exists for `(fig1SCG, 1)` (standard Lean axioms). -/
theorem fig1_no_validAdjustmentSet (t : ℤ) : ¬ ∃ Z : Finset (Fin 3 × ℤ),
    IsValidAdjustmentSetOver.{0} (IsCandidateFTCGOfSCG fig1SCG 1) 0 1 t 1 Z :=
  fun ⟨_, h⟩ ↦ fig1_not_doFreeIdentifiable t (isDoFreeIdentifiable_of_isValidAdjustmentSetOver h)

end ExampleOne

/-! ### Section 4: Non-Identifiable Descendant-Conflicting Backdoor Example (`3` Series) -/
section ExampleTwo

/-- Three-vertex SCG with a non-blocked descendant backdoor path (`0 = X`, `1 = Y`, `2 = Z`). -/
def fig2SCG : Digraph (Fin 3) where Adj u v :=
  (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 0) ∨ (u = 2 ∧ v = 2)
/-- Adjacency characterization for `fig2SCG`. -/
@[simp, grind =] theorem fig2SCG_adj (u v : Fin 3) : fig2SCG.Adj u v ↔ (u = 0 ∧ v = 1) ∨
    (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 0) ∨ (u = 2 ∧ v = 2) := .rfl
/-- First candidate FTCG for `fig2SCG` (`maxLag = 1`). -/
def fig2FTCG1 : FTCG (Fin 3) := mkFTCG1 ![1, 2, 0] (fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 0))
  (fun u v ↦ (u = 0 ∧ v = 0) ∨ (u = 2 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)) (by decide)
/-- Adjacency characterization for `fig2FTCG1`. -/
@[simp, grind =] theorem fig2FTCG1_adj (a b : Fin 3 × ℤ) : fig2FTCG1.graph.Adj a b ↔
    (b.2 = a.2 ∧ ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 2 ∧ b.1 = 0))) ∨ (b.2 = a.2 + 1 ∧ ((a.1 = 0 ∧
      b.1 = 0) ∨ (a.1 = 2 ∧ b.1 = 2) ∨ (a.1 = 1 ∧ b.1 = 2) ∨ (a.1 = 2 ∧ b.1 = 0))) :=
  mkFTCG1_adj ..
/-- Maximal lag of `fig2FTCG1` is `1`. -/
@[simp, grind =] theorem fig2FTCG1_maxLag : fig2FTCG1.maxLag = 1 := by rfl
/-- Second candidate FTCG for `fig2SCG` (`maxLag = 1`). -/
def fig2FTCG2 : FTCG (Fin 3) := mkFTCG1 ![0, 1, 2] (fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2))
  (fun u v ↦ (u = 0 ∧ v = 0) ∨ (u = 2 ∧ v = 2) ∨ (u = 2 ∧ v = 0)) (by decide)
/-- Adjacency characterization for `fig2FTCG2`. -/
@[simp, grind =] theorem fig2FTCG2_adj (a b : Fin 3 × ℤ) : fig2FTCG2.graph.Adj a b ↔
    (b.2 = a.2 ∧ ((a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 2))) ∨ (b.2 = a.2 + 1 ∧ ((a.1 = 0 ∧
      b.1 = 0) ∨ (a.1 = 2 ∧ b.1 = 2) ∨ (a.1 = 2 ∧ b.1 = 0))) := mkFTCG1_adj ..
/-- Maximal lag of `fig2FTCG2` is `1`. -/
@[simp, grind =] theorem fig2FTCG2_maxLag : fig2FTCG2.maxLag = 1 := by rfl

/-- Both `fig2FTCG1` and `fig2FTCG2` are candidate FTCGs of `(fig2SCG, 1)`. -/
theorem fig2_candidates :
    IsCandidateFTCGOfSCG fig2SCG 1 fig2FTCG1 ∧ IsCandidateFTCGOfSCG fig2SCG 1 fig2FTCG2 :=
  ⟨cand_of_step fig2SCG fig2FTCG1_maxLag (by simp only [fig2SCG_adj, fig2FTCG1_adj]; decide),
   cand_of_step fig2SCG fig2FTCG2_maxLag (by simp only [fig2SCG_adj, fig2FTCG2_adj]; decide)⟩

/-- `fig2SCG` violates the SCG identifiability condition via the active descendant-interior
backdoor path `[0, 2, 1]` for `P(y_t | do(x_{t-1}))` (standard Lean axioms). -/
theorem fig2_not_identifiableCond :
    ¬ IsSCGIdentifiableCond fig2SCG (x := (0 : Fin 3)) (y := 1) (by decide) 1 := by
  rw [isSCGIdentifiableCond_iff]; rintro (hn | ⟨_, hnot⟩)
  · exact hn (mem_ancSet_iff.mpr (.single (by simp)))
  · refine hnot (.inr ⟨[0, 2, 1], isBackdoorPath_iff.mpr ⟨isVertexPath_iff.mpr ⟨by decide, rfl,
        rfl, List.isChain_cons_cons.mpr ⟨.inr (by simp), List.isChain_cons_cons.mpr
          ⟨.inr (by simp), List.isChain_singleton _⟩⟩⟩, 2, [1], rfl, by simp⟩,
      isSigmaActiveEmpty_iff.mpr fun h ↦ ?_, fun v hv ↦ ?_, .inl (by simp)⟩)
    · rw [isSigmaBlockedEmpty_iff] at h; rcases h with ⟨i, hi, h1, _⟩
      obtain rfl : i = 0 := by simp at hi; omega
      simp at h1
    · obtain rfl : v = 2 := by simpa using hv
      exact mem_descSet_iff.mpr (.tail (.single (b := 1) (by simp)) (by simp))

private lemma fig2_bd (t : ℤ) :
    (IsAmbiguousVertex fig2SCG 1 0 1 t 1 (2, t - 1) ∧
        IsAmbiguousVertex fig2SCG 1 0 1 t 1 (0, t)) ∧
      ¬ ∃ Z : Set (Fin 3 × ℤ),
        IsBackdoorOverCandidates (IsCandidateFTCGOfSCG fig2SCG 1) 0 1 t 1 Z :=
  ambig_no_bd_4 fig2_candidates.1 fig2_candidates.2 (2, t - 1) (0, t) (by simp)
    (by simp [Prod.ext_iff]; omega) (by simp) (by simp) (by simp)
    ⟨(0, t - 1), rfl, .tail (.single (b := (1, t - 1)) (by simp)) (by simp)⟩
    ⟨(0, t - 1), rfl, .single (by simp)⟩
    ⟨(0, t - 1), rfl, .tail (.single (b := (0, t)) (by simp)) (by simp)⟩ (by simp [Prod.ext_iff])

/-- `(2, t - 1)` and `(0, t)` are ambiguous vertices in `(fig2SCG, 1)` (standard Lean axioms). -/
theorem fig2_ambiguous_vertex (t : ℤ) : IsAmbiguousVertex fig2SCG 1 0 1 t 1 (2, t - 1) ∧
    IsAmbiguousVertex fig2SCG 1 0 1 t 1 (0, t) := (fig2_bd t).1
/-- No set `Z` satisfies `IsBackdoorOverCandidates` for `(fig2SCG, 1)`
(standard Lean axioms). -/
theorem fig2_no_backdoor (t : ℤ) : ¬ ∃ Z : Set (Fin 3 × ℤ),
    IsBackdoorOverCandidates (IsCandidateFTCGOfSCG fig2SCG 1) 0 1 t 1 Z := (fig2_bd t).2

/-- No finite valid adjustment set exists for `(fig2SCG, 1)` (standard Lean axioms). -/
theorem fig2_no_validAdjustmentSet (t : ℤ) : ¬ ∃ Z : Finset (Fin 3 × ℤ),
    IsValidAdjustmentSetOver.{0} (IsCandidateFTCGOfSCG fig2SCG 1) 0 1 t 1 Z := by
  rintro ⟨Z, hval⟩; by_cases h0 : (0, t - 1) ∈ Z
  · let v : Fin 2 → Fin 3 × ℤ := ![(0, t - 1), (1, t)]
    have hinj : Injective v := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp [v, Prod.ext_iff] at h <;> omega
    have hpa : ∀ i j, (![none, none] : Fin 2 → Option (Fin 2)) i = some j →
        fig2FTCG1.graph.Adj (v j) (v i) := fun i j h ↦ by fin_cases i <;> fin_cases j <;> cases h
    by_cases h1 : (1, t) ∈ Z
    · have heq := val_adj_core_eq hval fig2_candidates.1 v hinj 0 1 rfl rfl ![none, none] hpa
        ![0, 1] (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
        fun i ↦ by fin_cases i <;> simp [v, h0, h1]
      simp [sum_fin2, coreDoJoint, coreJoint, Fin.prod_univ_two] at heq
    · have heq := val_adj_core_eq hval fig2_candidates.1 v hinj 0 1 rfl rfl ![none, none] hpa ![0]
        (fun i j _ ↦ Subsingleton.elim i j) fun i ↦ by fin_cases i <;> simp [v, h0, h1]
      simp [sum_fin2, sum_fin1, coreDoJoint, coreJoint, Fin.prod_univ_two] at heq
  · by_cases hxy : (0, t) ∈ Z ∨ (1, t) ∈ Z
    · let v : Fin 3 → Fin 3 × ℤ := ![(0, t - 1), (0, t), (1, t)]
      have hinj : Injective v := fun i j h ↦ by
        fin_cases i <;> fin_cases j <;> simp [v, Prod.ext_iff] at h <;> omega
      have hpa : ∀ i j, (![none, some 0, some 1] : Fin 3 → Option (Fin 3)) i = some j →
          fig2FTCG1.graph.Adj (v j) (v i) := fun i j h ↦ by
        fin_cases i <;> fin_cases j <;> cases h <;> simp [v]
      have h3 (a : Fin 3) (ha : a = 1 ∨ a = 2)
          (hZ : ∀ i, v i ∈ Z ↔ i ∈ Set.range ![a]) : False := by
        have heq := val_adj_core_eq hval fig2_candidates.1 v hinj 0 2 rfl rfl
          ![none, some 0, some 1] hpa ![a] (fun i j _ ↦ Subsingleton.elim i j) hZ
        simp [sum_fin3, sum_fin1, coreDoJoint, coreJoint, Fin.prod_univ_three, pairProb] at heq
        rcases ha with rfl | rfl <;> norm_num at heq
      by_cases hx : (0, t) ∈ Z
      · by_cases hy : (1, t) ∈ Z
        · have heq := val_adj_core_eq hval fig2_candidates.1 v hinj 0 2 rfl rfl
            ![none, some 0, some 1] hpa ![1, 2]
            (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
            fun i ↦ by fin_cases i <;> simp [v, h0, hx, hy]
          simp [sum_fin3, sum_fin2, coreDoJoint, coreJoint, Fin.prod_univ_three, pairProb] at heq
          norm_num at heq
        · exact h3 1 (.inl rfl) fun i ↦ by fin_cases i <;> simp [v, h0, hx, hy]
      · exact h3 2 (.inr rfl) fun i ↦ by fin_cases i <;> simp [v, h0, hx, hxy.resolve_left hx]
    · push Not at hxy; rcases hxy with ⟨hx, hy⟩; by_cases h2 : (2, t - 1) ∈ Z
      · let v : Fin 5 → Fin 3 × ℤ := ![(0, t - 1), (1, t - 1), (2, t - 1), (0, t), (1, t)]
        have hinj : Injective v := fun i j h ↦ by
          fin_cases i <;> fin_cases j <;> simp [v, Prod.ext_iff] at h <;> omega
        have hpa : ∀ i j, (![none, some 0, some 1, some 2, some 3] : Fin 5 → Option (Fin 5)) i =
            some j → fig2FTCG2.graph.Adj (v j) (v i) := fun i j h ↦ by
          fin_cases i <;> fin_cases j <;> cases h <;> simp [v]
        by_cases h1 : (1, t - 1) ∈ Z
        · have heq := val_adj_core_eq hval fig2_candidates.2 v hinj 0 4 rfl rfl
            ![none, some 0, some 1, some 2, some 3] hpa ![1, 2]
            (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
            fun i ↦ by fin_cases i <;> simp [v, h0, h1, h2, hx, hy]
          simp only [sum_fin5, sum_fin2, coreDoJoint, coreJoint, Fin.prod_univ_five, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.forall_fin_two,
            Fintype.sum_bool, Bool.false_eq_true, false_and, true_and, and_true, ↓reduceIte,
            add_zero, pairProb] at heq; norm_num at heq
        · have heq := val_adj_core_eq hval fig2_candidates.2 v hinj 0 4 rfl rfl
            ![none, some 0, some 1, some 2, some 3] hpa ![2] (fun i j _ ↦ Subsingleton.elim i j)
            fun i ↦ by fin_cases i <;> simp [v, h0, h1, h2, hx, hy]
          simp only [sum_fin5, sum_fin1, coreDoJoint, coreJoint, Fin.prod_univ_five, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.forall_fin_one,
            Fintype.sum_bool, Bool.false_eq_true, false_and, true_and, ↓reduceIte, add_zero,
            pairProb] at heq; norm_num at heq
      · let v : Fin 4 → Fin 3 × ℤ := ![(0, t - 1), (2, t - 1), (0, t), (1, t)]
        have heq := val_adj_core_eq hval fig2_candidates.1 v (fun i j h ↦ by
            fin_cases i <;> fin_cases j <;> simp [v, Prod.ext_iff] at h <;> omega) 0 3 rfl rfl
          ![some 1, none, some 1, some 2]
          (fun i j h ↦ by fin_cases i <;> fin_cases j <;> cases h <;> simp [v])
          Fin.elim0 (fun i ↦ i.elim0) fun i ↦ by fin_cases i <;> simp [v, h0, h2, hx, hy]
        simp [sum_fin4, coreDoJoint, coreJoint, Fin.prod_univ_four, pairProb] at heq
        norm_num at heq

end ExampleTwo

/-! ### Section 5: Non-Identifiable Bidirected Lag-Two Example (`2` Series) -/
section ExampleThree

/-- Two-vertex bidirected SCG with a self-loop on `X` (`0 = X`, `1 = Y`). -/
def fig3SCG : Digraph (Fin 2) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 0)
/-- Adjacency characterization for `fig3SCG`. -/
@[simp, grind =] theorem fig3SCG_adj (u v : Fin 2) : fig3SCG.Adj u v ↔
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 0) := .rfl
/-- First candidate FTCG for `fig3SCG` (`maxLag = 1`). -/
def fig3FTCG1 : FTCG (Fin 2) := mkFTCG1 ![1, 0] (fun u v ↦ u = 1 ∧ v = 0)
  (fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 0)) (by decide)
/-- Adjacency characterization for `fig3FTCG1`. -/
@[simp, grind =] theorem fig3FTCG1_adj (a b : Fin 2 × ℤ) : fig3FTCG1.graph.Adj a b ↔
    (b.2 = a.2 ∧ a.1 = 1 ∧ b.1 = 0) ∨ (b.2 = a.2 + 1 ∧ ((a.1 = 0 ∧ b.1 = 1) ∨
      (a.1 = 1 ∧ b.1 = 0) ∨ (a.1 = 0 ∧ b.1 = 0))) := mkFTCG1_adj ..
/-- Maximal lag of `fig3FTCG1` is `1`. -/
@[simp, grind =] theorem fig3FTCG1_maxLag : fig3FTCG1.maxLag = 1 := by rfl
/-- Second candidate FTCG for `fig3SCG` (`maxLag = 1`). -/
def fig3FTCG2 : FTCG (Fin 2) := mkFTCG1 ![0, 1] (fun u v ↦ u = 0 ∧ v = 1)
  (fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 0)) (by decide)
/-- Adjacency characterization for `fig3FTCG2`. -/
@[simp, grind =] theorem fig3FTCG2_adj (a b : Fin 2 × ℤ) : fig3FTCG2.graph.Adj a b ↔
    (b.2 = a.2 ∧ a.1 = 0 ∧ b.1 = 1) ∨ (b.2 = a.2 + 1 ∧ ((a.1 = 0 ∧ b.1 = 1) ∨
      (a.1 = 1 ∧ b.1 = 0) ∨ (a.1 = 0 ∧ b.1 = 0))) := mkFTCG1_adj ..
/-- Maximal lag of `fig3FTCG2` is `1`. -/
@[simp, grind =] theorem fig3FTCG2_maxLag : fig3FTCG2.maxLag = 1 := by rfl

/-- Both `fig3FTCG1` and `fig3FTCG2` are candidate FTCGs of `(fig3SCG, 1)`. -/
theorem fig3_candidates :
    IsCandidateFTCGOfSCG fig3SCG 1 fig3FTCG1 ∧ IsCandidateFTCGOfSCG fig3SCG 1 fig3FTCG2 :=
  ⟨cand_of_step fig3SCG fig3FTCG1_maxLag (by simp only [fig3SCG_adj, fig3FTCG1_adj]; decide),
   cand_of_step fig3SCG fig3FTCG2_maxLag (by simp only [fig3SCG_adj, fig3FTCG2_adj]; decide)⟩

/-- `fig3SCG` violates the SCG identifiability condition at lag `γ = 2` for
`P(y_t | do(x_{t-2}))` (standard Lean axioms). -/
theorem fig3_not_identifiableCond :
    ¬ IsSCGIdentifiableCond fig3SCG (x := (0 : Fin 2)) (y := 1) (by decide) 2 := by
  rw [isSCGIdentifiableCond_iff]; rintro (hn | ⟨_, hnot⟩)
  · exact hn (mem_ancSet_iff.mpr (.single (by simp)))
  · exact hnot (.inr ⟨[0, 1], isBackdoorPath_iff.mpr ⟨isVertexPath_iff.mpr ⟨by decide, rfl, rfl,
        List.isChain_cons_cons.mpr ⟨.inr (by simp), List.isChain_singleton _⟩⟩,
      1, [], rfl, by simp⟩,
      isSigmaActiveEmpty_iff.mpr (not_isSigmaBlockedEmpty_of_length_le_two (by decide)),
      fun _ h ↦ by simp at h, .inr (.inl ⟨rfl, by decide⟩)⟩)

private lemma fig3_bd (t : ℤ) :
    (IsAmbiguousVertex fig3SCG 1 0 1 t 2 (1, t - 2) ∧
        IsAmbiguousVertex fig3SCG 1 0 1 t 2 (0, t - 1)) ∧
      ¬ ∃ Z : Set (Fin 2 × ℤ),
        IsBackdoorOverCandidates (IsCandidateFTCGOfSCG fig3SCG 1) 0 1 t 2 Z :=
  ambig_no_bd_4 fig3_candidates.1 fig3_candidates.2 (1, t - 2) (0, t - 1) (by simp)
    (by simp [Prod.ext_iff]) (by simp) (by simp; omega) (by simp)
    ⟨(0, t - 2), rfl, .single (by simp)⟩ ⟨(0, t - 2), rfl, .single (by simp; omega)⟩
    ⟨(0, t - 2), rfl, .tail (.single (b := (0, t - 1)) (by simp; omega)) (by simp)⟩
    (by simp [Prod.ext_iff])

/-- `(1, t - 2)` and `(0, t - 1)` are ambiguous vertices in `(fig3SCG, 1)` at lag `γ = 2`
(standard Lean axioms). -/
theorem fig3_ambiguous_vertex (t : ℤ) : IsAmbiguousVertex fig3SCG 1 0 1 t 2 (1, t - 2) ∧
    IsAmbiguousVertex fig3SCG 1 0 1 t 2 (0, t - 1) := (fig3_bd t).1
/-- No set `Z` satisfies `IsBackdoorOverCandidates` for `(fig3SCG, 1)` at lag `γ = 2`
(standard Lean axioms). -/
theorem fig3_no_backdoor (t : ℤ) : ¬ ∃ Z : Set (Fin 2 × ℤ),
    IsBackdoorOverCandidates (IsCandidateFTCGOfSCG fig3SCG 1) 0 1 t 2 Z := (fig3_bd t).2

/-- `P(y_t | do(x_{t-2}))` is not do-free identifiable over `(fig3SCG, 1)`
(standard Lean axioms). -/
theorem fig3_not_doFreeIdentifiable (t : ℤ) :
    ¬ IsDoFreeIdentifiable.{0} (IsCandidateFTCGOfSCG fig3SCG 1) 0 1 t 2 := by
  let v : Fin 4 → Fin 2 × ℤ := ![(0, t - 2), (1, t - 2), (0, t - 1), (1, t)]
  refine not_doFree_of_core fig3_candidates.1 fig3_candidates.2 v (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [v, Prod.ext_iff] at hij <;> omega)
    0 3 rfl rfl ![some 1, none, some 1, some 2] ![none, some 0, some 1, some 2]
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> cases hij <;> simp [v]; omega)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> cases hij <;> simp [v]; omega)
    (fun ω ↦ by
      simp only [coreJoint, Fin.prod_univ_four, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, pairProb_symm (ω 1) (ω 0)]; ring)
    (by
      simp only [sum_fin4, coreDoJoint, Fin.prod_univ_four, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
        pairProb]; norm_num)

/-- No valid adjustment set exists for `(fig3SCG, 1)` at lag `γ = 2` (standard Lean axioms). -/
theorem fig3_no_validAdjustmentSet (t : ℤ) : ¬ ∃ Z : Finset (Fin 2 × ℤ),
    IsValidAdjustmentSetOver.{0} (IsCandidateFTCGOfSCG fig3SCG 1) 0 1 t 2 Z :=
  fun ⟨_, h⟩ ↦ fig3_not_doFreeIdentifiable t (isDoFreeIdentifiable_of_isValidAdjustmentSetOver h)

end ExampleThree

/-! ### Section 6: Outcome-Loop Non-Identifiability, Walk Contrast, and Loop Removal -/
section ExampleFourAndRemark

/-- Two-vertex bidirected SCG with self-loops on both `X` and `Y` (`0 = X`, `1 = Y`). -/
def fig4SCG : Digraph (Fin 2) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1)
/-- Adjacency characterization for `fig4SCG`. -/
@[simp, grind =] theorem fig4SCG_adj (u v : Fin 2) : fig4SCG.Adj u v ↔
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1) := .rfl
/-- First candidate FTCG for `fig4SCG` (`maxLag = 1`). -/
def fig4FTCG1 : FTCG (Fin 2) := mkFTCG1 ![1, 0] (fun u v ↦ u = 1 ∧ v = 0)
  (fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1)) (by decide)
/-- Adjacency characterization for `fig4FTCG1`. -/
@[simp, grind =] theorem fig4FTCG1_adj (a b : Fin 2 × ℤ) : fig4FTCG1.graph.Adj a b ↔
    (b.2 = a.2 ∧ a.1 = 1 ∧ b.1 = 0) ∨ (b.2 = a.2 + 1 ∧ ((a.1 = 0 ∧ b.1 = 1) ∨
      (a.1 = 1 ∧ b.1 = 0) ∨ (a.1 = 0 ∧ b.1 = 0) ∨ (a.1 = 1 ∧ b.1 = 1))) := mkFTCG1_adj ..
/-- Maximal lag of `fig4FTCG1` is `1`. -/
@[simp, grind =] theorem fig4FTCG1_maxLag : fig4FTCG1.maxLag = 1 := by rfl
/-- Second candidate FTCG for `fig4SCG` (`maxLag = 1`). -/
def fig4FTCG2 : FTCG (Fin 2) := mkFTCG1 ![0, 1] (fun u v ↦ u = 0 ∧ v = 1)
  (fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1)) (by decide)
/-- Adjacency characterization for `fig4FTCG2`. -/
@[simp, grind =] theorem fig4FTCG2_adj (a b : Fin 2 × ℤ) : fig4FTCG2.graph.Adj a b ↔
    (b.2 = a.2 ∧ a.1 = 0 ∧ b.1 = 1) ∨ (b.2 = a.2 + 1 ∧ ((a.1 = 0 ∧ b.1 = 1) ∨
      (a.1 = 1 ∧ b.1 = 0) ∨ (a.1 = 0 ∧ b.1 = 0) ∨ (a.1 = 1 ∧ b.1 = 1))) := mkFTCG1_adj ..
/-- Maximal lag of `fig4FTCG2` is `1`. -/
@[simp, grind =] theorem fig4FTCG2_maxLag : fig4FTCG2.maxLag = 1 := by rfl

/-- Both `fig4FTCG1` and `fig4FTCG2` are candidate FTCGs of `(fig4SCG, 1)`. -/
theorem fig4_candidates :
    IsCandidateFTCGOfSCG fig4SCG 1 fig4FTCG1 ∧ IsCandidateFTCGOfSCG fig4SCG 1 fig4FTCG2 :=
  ⟨cand_of_step fig4SCG fig4FTCG1_maxLag (by simp only [fig4SCG_adj, fig4FTCG1_adj]; decide),
   cand_of_step fig4SCG fig4FTCG2_maxLag (by simp only [fig4SCG_adj, fig4FTCG2_adj]; decide)⟩

/-- `fig4SCG` violates the SCG identifiability condition at lag `γ = 1` due to the self-loop on
`Y` for `P(y_t | do(x_{t-1}))` (standard Lean axioms). -/
theorem fig4_not_identifiableCond :
    ¬ IsSCGIdentifiableCond fig4SCG (x := (0 : Fin 2)) (y := 1) (by decide) 1 := by
  rw [isSCGIdentifiableCond_iff]; rintro (hn | ⟨_, hnot⟩)
  · exact hn (mem_ancSet_iff.mpr (.single (by simp)))
  · exact hnot (.inr ⟨[0, 1], isBackdoorPath_iff.mpr ⟨isVertexPath_iff.mpr ⟨by decide, rfl, rfl,
        List.isChain_cons_cons.mpr ⟨.inr (by simp), List.isChain_singleton _⟩⟩,
      1, [], rfl, by simp⟩,
      isSigmaActiveEmpty_iff.mpr (not_isSigmaBlockedEmpty_of_length_le_two (by decide)),
      fun _ h ↦ by simp at h, .inr (.inr ⟨rfl, rfl,
        hasCycleThroughNonPair_iff_adj_self_or_exists_ne.mpr (.inl (by simp))⟩)⟩)

private lemma fig4_bd (t : ℤ) : IsAmbiguousVertex fig4SCG 1 0 1 t 1 (1, t - 1) ∧
    ¬ ∃ Z : Set (Fin 2 × ℤ),
      IsBackdoorOverCandidates (IsCandidateFTCGOfSCG fig4SCG 1) 0 1 t 1 Z :=
  ambig_no_bd_3 fig4_candidates.1 fig4_candidates.2 (1, t - 1) (by simp) (by simp) (by simp)
    ⟨(0, t - 1), rfl, .single (by simp)⟩ ⟨(0, t - 1), rfl, .single (by simp)⟩ (by simp)

/-- `(1, t - 1)` is an ambiguous vertex in `(fig4SCG, 1)` at lag `γ = 1`
(standard Lean axioms). -/
theorem fig4_ambiguous_vertex (t : ℤ) :
    IsAmbiguousVertex fig4SCG 1 0 1 t 1 (1, t - 1) := (fig4_bd t).1
/-- No set `Z` satisfies `IsBackdoorOverCandidates` for `(fig4SCG, 1)` at lag `γ = 1`
(standard Lean axioms). -/
theorem fig4_no_backdoor (t : ℤ) : ¬ ∃ Z : Set (Fin 2 × ℤ),
    IsBackdoorOverCandidates (IsCandidateFTCGOfSCG fig4SCG 1) 0 1 t 1 Z := (fig4_bd t).2
/-- `P(y_t | do(x_{t-1}))` is not do-free identifiable over `(fig4SCG, 1)`
(standard Lean axioms). -/
theorem fig4_not_doFreeIdentifiable (t : ℤ) :
    ¬ IsDoFreeIdentifiable.{0} (IsCandidateFTCGOfSCG fig4SCG 1) 0 1 t 1 :=
  core3_pair_not_doFree fig4_candidates.1 fig4_candidates.2 (1, t - 1) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp)
/-- No valid adjustment set exists for `(fig4SCG, 1)` at lag `γ = 1`
(standard Lean axioms). -/
theorem fig4_no_validAdjustmentSet (t : ℤ) : ¬ ∃ Z : Finset (Fin 2 × ℤ),
    IsValidAdjustmentSetOver.{0} (IsCandidateFTCGOfSCG fig4SCG 1) 0 1 t 1 Z :=
  fun ⟨_, h⟩ ↦ fig4_not_doFreeIdentifiable t (isDoFreeIdentifiable_of_isValidAdjustmentSetOver h)

/-- Contrast of ambiguous vs. non-ambiguous backdoor walks in `fig4FTCG2`:
`[(0, t - 1), (1, t - 1), (1, t)]` is ambiguous, while `[(0, t - 1), (0, t - 2), (1, t - 1),
(1, t)]` is non-ambiguous and blocked by `(0, t - 2) ∈ adjustmentSetA fig4SCG 1 0 t 1`
(standard Lean axioms). -/
theorem property1_example_walk (t : ℤ) :
    IsAmbiguousPath (0 : Fin 2) t 1 [(0, t - 1), (1, t - 1), (1, t)] ∧
      fig4FTCG2.graph.IsDirectedPathFromTo [(0, t - 1), (1, t - 1), (1, t)] (0, t - 1) (1, t) ∧
      ¬ IsAmbiguousPath (0 : Fin 2) t 1 [(0, t - 1), (0, t - 2), (1, t - 1), (1, t)] ∧
      (0, t - 2) ∈ adjustmentSetA fig4SCG 1 0 t 1 ∧
      ¬ IsAmbiguousVertex fig4SCG 1 0 1 t 1 (0, t - 2) ∧
      ∃ w₁ : (fig4FTCG2.graph.deleteOutEdges {(0, t - 1)}).SignedWalk (0, t - 1) (1, t),
        w₁.support = [(0, t - 1), (0, t - 2), (1, t - 1), (1, t)] ∧
        w₁.IsActive ∅ ∧ IsBackdoorPath fig4FTCG2.graph (0, t - 1) (1, t) w₁.support ∧
        ¬ w₁.IsActive {(0, t - 2)} ∧
        ¬ w₁.IsActive (adjustmentSetA fig4SCG 1 0 t 1 : Set (Fin 2 × ℤ)) := by
  let x₀ : Fin 2 × ℤ := (0, t - 1)
  let w₁ : (fig4FTCG2.graph.deleteOutEdges {x₀}).SignedWalk x₀ (1, t) :=
    .consBwd ((fig4FTCG2.graph.deleteOutEdges_adj {x₀} (0, t - 2) x₀).mpr
        ⟨by simp [x₀], by simp [x₀]; omega⟩)
      (.consFwd ((fig4FTCG2.graph.deleteOutEdges_adj {x₀} (0, t - 2) (1, t - 1)).mpr
          ⟨by simp [x₀], by simp; omega⟩)
        (.consFwd ((fig4FTCG2.graph.deleteOutEdges_adj {x₀} (1, t - 1) (1, t)).mpr
            ⟨by simp [x₀], by simp⟩) .nil))
  have hna : ¬ IsAmbiguousPath (0 : Fin 2) t 1 w₁.support := fun h ↦ by
    rw [isAmbiguousPath_iff] at h; have := h (0, t - 2) (by dsimp only [w₁]; simp); omega
  obtain ⟨_, _, _, _, hblock⟩ := property_one_non_ambiguous_blocked fig4_candidates.2 w₁ hna
  refine ⟨by simp [isAmbiguousPath_iff], ⟨⟨by simp, by simp [Prod.ext_iff],
      List.isChain_cons_cons.mpr ⟨by simp, List.isChain_cons_cons.mpr ⟨by simp,
        List.isChain_singleton _⟩⟩⟩, rfl, rfl⟩,
    by dsimp only [w₁, x₀] at hna; exact hna,
    mem_adjustmentSetA_iff.mpr ⟨by omega, by omega, .inr (by simp)⟩,
    not_isAmbiguousVertex_of_lt (by simp), w₁, rfl, by dsimp only [w₁]; simp,
    (isBackdoorPath_of_nodup_signedWalk_deleteOutEdges (by simp [x₀]) w₁
      (by dsimp only [w₁, x₀]; simp [Prod.ext_iff])).2,
    by dsimp only [w₁]; simp, hblock⟩

/-- Summary causal graph obtained from `fig4SCG` by removing the self-loop on `Y = 1`. -/
def fig4NoYLoopSCG : Digraph (Fin 2) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 0)
/-- Adjacency characterization for `fig4NoYLoopSCG`. -/
@[simp, grind =] theorem fig4NoYLoopSCG_adj (u v : Fin 2) : fig4NoYLoopSCG.Adj u v ↔
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 0) := .rfl

/-- Removing `Y → Y` from `fig4SCG` restores `IsSCGIdentifiableCond`, valid adjustment by
`adjustmentSetA`, and do-free identifiability at lag `γ = 1` (standard Lean axioms). -/
theorem fig4NoYLoop_identifiable (γmax : ℕ) (t : ℤ) :
    IsSCGIdentifiableCond fig4NoYLoopSCG (x := (0 : Fin 2)) (y := 1) (by decide) 1 ∧
      IsBackdoorOverCandidates (IsCandidateFTCGOfSCG fig4NoYLoopSCG γmax) 0 1 t 1
        (adjustmentSetA fig4NoYLoopSCG γmax 0 t 1 : Set (Fin 2 × ℤ)) ∧
      IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfSCG fig4NoYLoopSCG γmax) 0 1 t 1
        (adjustmentSetA fig4NoYLoopSCG γmax 0 t 1) ∧
      IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfSCG fig4NoYLoopSCG γmax) 0 1 t 1 := by
  have hcond : IsSCGIdentifiableCond fig4NoYLoopSCG (x := (0 : Fin 2)) (y := 1) (by decide) 1 := by
    refine isSCGIdentifiableCond_iff.mpr (.inr ⟨mem_ancSet_iff.mpr (.single (by simp)), ?_⟩)
    rintro (⟨_, hcyc⟩ | ⟨πs, hbd, _, _, hgt | ⟨_, hne⟩ | ⟨_, _, hnp⟩⟩)
    · rw [hasCycleGtThrough_iff_exists_ne_transGen] at hcyc
      rcases hcyc with ⟨⟨w, hw⟩, hne, _⟩; fin_cases w; exacts [hne rfl, hw rfl]
    · have hlen := (isVertexPath_iff.mp (isBackdoorPath_iff.mp hbd).1).1.length_le_card
      simp only [Fintype.card_fin] at hlen; omega
    · exact hne rfl
    · rw [hasCycleThroughNonPair_iff_adj_self_or_exists_ne] at hnp
      rcases hnp with h11 | ⟨c, _, w, _, hw0, hw1⟩
      · simp at h11
      · fin_cases w <;> contradiction
  exact ⟨hcond, scg_identifiable hcond⟩

end ExampleFourAndRemark

end Papers.arxiv_2310_14691
