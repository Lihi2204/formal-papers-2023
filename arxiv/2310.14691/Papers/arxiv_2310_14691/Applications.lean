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
# Real-World Applications and Thermoregulation Lag Analysis

Formalizes the four real-world SCG application models of Assaad, Devijver, Gaussier, Gössler, and
Meynaoui (`arXiv:2310.14691`, UAI 2024 camera-ready source
`Identification_Summary_UAI24_Camera_Ready.tex:590-628`, `figure6.tex`) under standard Lean axioms.

## Main declarations

- Nephrology: `nephrologySCG`, `nephrology_01_identifiable`, `nephrology_10_identifiable`.
- Finance: `financeSCG`, `finance_01_identifiable`, `finance_10_cond_fails`,
  `finance_10_lag_one_not_identifiable`.
- System monitoring: `systemMonitoringSCG`, `systemMonitoring_all_pairs_identifiable`,
  `systemMonitoring_netIn_cpu_identifiable`.
- Thermoregulation: `Room`, `thermoregulationSCG`, `thermoregulation_hasCycleGt`,
  `thermoregulation_cond_fails_pos`, `thermoregulation_lag_one_not_identifiable`,
  `thermoregulation_lag_zero_identifiable`.

## Source correspondence

- `\label{sec:real_app}` (`Identification_Summary_UAI24_Camera_Ready.tex:590-628`, `figure6.tex`):
  `\label{fig:real_nephro}` (`figure6.tex:28-48`, `604-608`), `\label{fig:real_eco}` (`50-67`,
  `611-612`), `\label{fig:real_it}` (`71-110`, `614-620`), and
  `\label{fig:real_thermoregulation}` (`114-153`, `622-628`).

## Formalization Notes

- Thermoregulation (`\label{sec:real_app}`, `622-628`): `(LivingRoom, Office)` is claimed
  identifiable for every lag because `Cycles(LivingRoom, G \ {Office}) = \emptyset`; in
  `thermoregulationSCG`, `[LivingRoom, Kitchen]` forms a `2`-cycle avoiding `Office`
  (`thermoregulation_hasCycleGt`), so the sufficient condition fails for `γ ≠ 0`
  (`thermoregulation_cond_fails_pos`), lag-`1` total effects are not do-free identifiable
  (`thermoregulation_lag_one_not_identifiable`), and lag-`0` remains identifiable
  (`thermoregulation_lag_zero_identifiable`).
-/

public section

open Function Relation ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2310_14691

universe u

/-! ### Section 1: Shared Candidate-FTCG and Boolean CPT Helpers -/
section ApplicationHelpers

private lemma acyclic_of_rank {V : Type*} {adj : V × ℤ → V × ℤ → Prop} (rk : V × ℤ → ℤ)
    (h : ∀ a b, adj a b → rk a < rk b) : (⟨adj⟩ : Digraph (V × ℤ)).IsAcyclic := by
  intro v hv; suffices hlt : ∀ {a b}, TransGen adj a b → rk a < rk b from lt_irrefl _ (hlt hv)
  intro a b hab
  induction hab with | single h₁ => exact h _ _ h₁ | tail _ h₁ ih => exact ih.trans (h _ _ h₁)

private lemma exists_candidateFTCGOfSCG {V : Type*} (Gs : Digraph V) (γmax : ℕ)
    (hγ : 1 ≤ γmax) : ∃ Gf : FTCG V, IsCandidateFTCGOfSCG Gs γmax Gf := by
  refine ⟨⟨⟨fun a b ↦ Gs.Adj a.1 b.1 ∧ b.2 = a.2 + 1⟩, γmax,
    acyclic_of_rank Prod.snd (fun _ _ ⟨_, ht⟩ ↦ by omega),
    by rintro _ _ _ _ ⟨_, h⟩; omega, by rintro _ _ _ _ ⟨_, h⟩; omega,
    fun _ _ _ _ _ ↦ ⟨fun ⟨h1, _⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, _⟩ ↦ ⟨h1, by omega⟩⟩⟩, ?_⟩
  rw [isCandidateFTCGOfSCG_iff]; refine ⟨rfl, ?_⟩; ext u v; simp only [derivedSCG_adj]
  exact ⟨fun ⟨_, _, h, _⟩ ↦ h, fun h ↦ ⟨1, hγ, h, by omega⟩⟩

private def lag1FTCG {V : Type*} (adj0 adj1 : V → V → Prop) (rk : V → ℕ) (M : ℕ)
    (hM : ∀ v, rk v ≤ M) (h0 : ∀ a b, adj0 a b → rk a < rk b) : FTCG V where
  graph := ⟨fun a b ↦ (b.2 = a.2 ∧ adj0 a.1 b.1) ∨ (b.2 = a.2 + 1 ∧ adj1 a.1 b.1)⟩
  maxLag := 1
  acyclic := acyclic_of_rank (fun x ↦ (M + 1 : ℤ) * x.2 + (rk x.1 : ℤ)) fun a b h ↦ by
    rcases h with ⟨ht, ha⟩ | ⟨ht, _⟩
    · rw [ht]; have := h0 _ _ ha; omega
    · rw [ht, mul_add, mul_one]; have := hM a.1; omega
  temporal_priority := by rintro _ _ _ _ (⟨h, _⟩ | ⟨h, _⟩) <;> omega
  lag_le := by rintro _ _ _ _ (⟨h, _⟩ | ⟨h, _⟩) <;> omega
  time_consistent := fun _ _ _ _ _ ↦
    ⟨fun h ↦ h.elim (fun ⟨_, ha⟩ ↦ .inl ⟨by omega, ha⟩) (fun ⟨_, ha⟩ ↦ .inr ⟨by omega, ha⟩),
     fun h ↦ h.elim (fun ⟨_, ha⟩ ↦ .inl ⟨by omega, ha⟩) (fun ⟨_, ha⟩ ↦ .inr ⟨by omega, ha⟩)⟩

private lemma lag1FTCG_isCand {V : Type*} (Gs : Digraph V) (adj0 adj1 : V → V → Prop)
    (rk : V → ℕ) (M : ℕ) (hM : ∀ v, rk v ≤ M) (h0 : ∀ a b, adj0 a b → rk a < rk b)
    (hcov : ∀ u v, Gs.Adj u v ↔ adj0 u v ∨ adj1 u v) :
    IsCandidateFTCGOfSCG Gs 1 (lag1FTCG adj0 adj1 rk M hM h0) := by
  rw [isCandidateFTCGOfSCG_iff]; refine ⟨rfl, ?_⟩; ext u v; rw [derivedSCG_adj, hcov]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.elim (fun ⟨_, ha⟩ ↦ .inl ha) (fun ⟨_, ha⟩ ↦ .inr ha),
    fun h ↦ h.elim (fun ha ↦ ⟨0, Nat.zero_le 1, .inl ⟨rfl, ha⟩⟩)
      (fun ha ↦ ⟨1, le_rfl, .inr ⟨by simp, ha⟩⟩)⟩

private lemma fin2_scg_identifiable_lag1 {G : Digraph (Fin 2)} {x y : Fin 2} (hxy : x ≠ y)
    (hadj : G.Adj x y) (hloop : ¬ G.Adj y y) (γmax : ℕ) (t : ℤ) :
    (1 ≤ γmax → ∃ Gf : FTCG (Fin 2), IsCandidateFTCGOfSCG G γmax Gf) ∧
      IsSCGIdentifiableCond G hxy 1 ∧
      IsBackdoorOverCandidates (IsCandidateFTCGOfSCG G γmax) x y t 1
        (adjustmentSetA G γmax x t 1 : Set (Fin 2 × ℤ)) ∧
      IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfSCG G γmax) x y t 1
        (adjustmentSetA G γmax x t 1) ∧
      IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfSCG G γmax) x y t 1 := by
  have hcond : IsSCGIdentifiableCond G hxy 1 := by
    rw [isSCGIdentifiableCond_iff]
    refine .inr ⟨mem_ancSet_iff.mpr (.single hadj), not_or.mpr ⟨fun ⟨_, hcyc⟩ ↦ ?_, ?_⟩⟩
    · rw [hasCycleGtThrough_iff_exists_ne_transGen] at hcyc
      rcases hcyc with ⟨⟨wv, hwv⟩, hwne, -⟩
      exact hwne (Subtype.ext (by fin_cases x <;> fin_cases y <;> fin_cases wv <;>
        first | exact absurd rfl hxy | exact absurd rfl hwv | rfl))
    · rintro ⟨πs, hbd, _, _, hgt | ⟨_, hne1⟩ | ⟨_, _, hnp⟩⟩
      · rw [isBackdoorPath_iff, isVertexPath_iff] at hbd
        rcases hbd with ⟨⟨hnd, -, -⟩, u, l', rfl, -⟩; rcases l' with _ | ⟨v, r⟩
        · simp at hgt
        · simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
          fin_cases x <;> fin_cases u <;> fin_cases v <;> simp_all
      · exact hne1 rfl
      · rw [hasCycleThroughNonPair_iff_adj_self_or_exists_ne] at hnp
        rcases hnp with hyy | ⟨_, _, w, _, hwx, hwy⟩
        · exact hloop hyy
        · fin_cases x <;> fin_cases y <;> fin_cases w <;>
            first | exact absurd rfl hxy | exact absurd rfl hwx | exact absurd rfl hwy
  exact ⟨exists_candidateFTCGOfSCG G γmax, hcond, scg_identifiable hcond⟩

private noncomputable def symBoolStep (a b : Bool) : ℝ := if a = b then 3 / 4 else 1 / 4

private lemma symBoolStep_pos (a b : Bool) : 0 < symBoolStep a b := by
  dsimp [symBoolStep]; split_ifs <;> norm_num

private lemma symBoolStep_comm (a b : Bool) : symBoolStep a b = symBoolStep b a := by
  cases a <;> cases b <;> simp [symBoolStep]

private lemma isProbDist_symBoolStep (a : Bool) : IsProbDist (symBoolStep a) := by
  rw [isProbDist_iff]; refine ⟨fun b ↦ (symBoolStep_pos a b).le, ?_⟩
  cases a <;> simp [symBoolStep] <;> norm_num

private noncomputable def boolCPT {U : Type*} (D : Digraph U)
    (par : ∀ v : U, Option (D.inNeighborSet v)) (v : U) (u : ∀ _ : D.inNeighborSet v, Bool)
    (b : Bool) : ℝ :=
  match par v with | none => 1 / 2 | some w => symBoolStep (u w) b

private lemma boolCPT_eval {S : Type*} {D : Digraph S}
    (par : ∀ v : S, Option (D.inNeighborSet v)) (v : S) (ω : S → Bool) :
    boolCPT D par v (fun w ↦ ω w.1) (ω v) =
      match Option.map Subtype.val (par v) with
      | none => 1 / 2 | some u => symBoolStep (ω u) (ω v) := by
  dsimp [boolCPT]; cases par v <;> rfl

private lemma isCondProbTableFamily_boolCPT {U : Type*} (D : Digraph U)
    (par : ∀ v : U, Option (D.inNeighborSet v)) :
    IsCondProbTableFamily (α := fun _ : U ↦ Bool) D (boolCPT D par) := by
  intro v u; cases h : par v with
  | none =>
    have hf : boolCPT D par v u = fun _ ↦ (1 / 2 : ℝ) := by funext b; dsimp [boolCPT]; rw [h]
    rw [hf]; exact isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩
  | some w => simpa [boolCPT, h] using isProbDist_symBoolStep (u w)

private lemma bayesianJointDist_boolCPT_pos {U : Type*} [Fintype U] (D : Digraph U)
    (par : ∀ v : U, Option (D.inNeighborSet v)) (ω : U → Bool) :
    0 < bayesianJointDist D (boolCPT D par) ω := by
  rw [bayesianJointDist_apply]; refine Finset.prod_pos fun v _ ↦ ?_
  dsimp [boolCPT]; cases par v <;> [norm_num; exact symBoolStep_pos _ _]

private lemma boolCPT_joint_eq_of_swap {S : Type*} [Fintype S] {D₁ D₂ : Digraph S}
    (par₁ : ∀ s : S, Option (D₁.inNeighborSet s))
    (par₂ : ∀ s : S, Option (D₂.inNeighborSet s)) {a b : S} (hab : a ≠ b)
    (ha₁ : Option.map Subtype.val (par₁ a) = some b) (hb₁ : par₁ b = none)
    (hb₂ : Option.map Subtype.val (par₂ b) = some a) (ha₂ : par₂ a = none)
    (hrest : ∀ s, s ≠ a → s ≠ b →
      Option.map Subtype.val (par₁ s) = Option.map Subtype.val (par₂ s)) :
    bayesianJointDist (α := fun _ : S ↦ Bool) D₁ (boolCPT D₁ par₁) =
      bayesianJointDist (α := fun _ : S ↦ Bool) D₂ (boolCPT D₂ par₂) := by
  classical
  ext ω; simp only [bayesianJointDist_apply]
  let f₁ s := boolCPT D₁ par₁ s (fun w ↦ ω w.1) (ω s)
  let f₂ s := boolCPT D₂ par₂ s (fun w ↦ ω w.1) (ω s)
  have hmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  change ∏ s : S, f₁ s = ∏ s : S, f₂ s
  rw [← Finset.mul_prod_erase Finset.univ f₁ (Finset.mem_univ a),
    ← Finset.mul_prod_erase Finset.univ f₂ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ f₁ hmem, ← Finset.mul_prod_erase _ f₂ hmem,
    ← mul_assoc, ← mul_assoc]
  have ha : f₁ a = f₂ b := by simp only [f₁, f₂, boolCPT_eval, ha₁, hb₂, symBoolStep_comm]
  have hb : f₁ b = f₂ a := by simp only [f₁, f₂, boolCPT_eval, hb₁, ha₂, Option.map_none]
  rw [ha, hb, mul_comm (f₂ b) (f₂ a)]; congr 1; refine Finset.prod_congr rfl fun s hs ↦ ?_
  have hs1 := Finset.mem_erase.mp hs
  simp only [f₁, f₂, boolCPT_eval, hrest s (Finset.mem_erase.mp hs1.2).1 hs1.1]

private lemma sum_pi_bool_factor_core {S : Type*} [Finite S] [inst1 : Fintype (S → Bool)]
    (S₀ : Finset S) [inst2 : Fintype {s : S // s ∉ S₀}] {k : ℕ}
    (e₀ : Fin k ≃ {s : S // s ∈ S₀}) (h : (Fin k → Bool) → ℝ) :
    (∑ ω : S → Bool, h (fun i ↦ ω (e₀ i).1) * ∏ _ : {s : S // s ∉ S₀}, (1 / 2 : ℝ)) =
      ∑ τ : Fin k → Bool, h τ := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let e₁ := Equiv.piEquivPiSubtypeProd (fun s ↦ s ∈ S₀) (fun _ : S ↦ Bool)
  let e₂ : ({s : S // s ∈ S₀} → Bool) ≃ (Fin k → Bool) := ⟨fun f i ↦ f (e₀ i),
    fun τ s ↦ τ (e₀.symm s), fun f ↦ funext fun s ↦ congrArg f (e₀.apply_symm_apply s),
    fun τ ↦ funext fun i ↦ congrArg τ (e₀.symm_apply_apply i)⟩
  rw [← Finset.sum_mul, Fintype.sum_equiv e₁ _ (fun p ↦ h (e₂ p.1))
      fun ω ↦ congrArg h (funext fun i ↦ by simp [e₁, e₂]), Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Equiv.sum_comp e₂ h, mul_comm (Fintype.card _ : ℝ), mul_assoc,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_congr (Equiv.refl {s : S // s ∉ S₀}),
    Nat.cast_pow, Nat.cast_ofNat, Finset.prod_const, Finset.card_univ, ← mul_pow]; norm_num

private lemma interventional_marginal_boolCPT_vec {S : Type*} [Fintype S]
    (D : Digraph S) (par : ∀ v : S, Option (D.inNeighborSet v)) {k : ℕ} [NeZero k]
    (vec : Fin k → S) (hinj : Injective vec) (i_y : Fin k)
    (hnone : ∀ s, (∀ i, vec i ≠ s) → par s = none) (p_idx : Fin k → Option (Fin k))
    (hpar : ∀ i : Fin k, i ≠ 0 →
      Option.map Subtype.val (par (vec i)) = Option.map vec (p_idx i)) :
    cylinderMarginal (interventionalJointDist D (boolCPT D par) (vec 0) true) {vec i_y}
        (singletonConfig (α := fun _ : S ↦ Bool) (vec i_y) true) =
      ∑ τ : Fin k → Bool, if τ i_y = true then ∏ i : Fin k,
        (if i = 0 then (if τ 0 = true then 1 else 0)
         else match p_idx i with
           | none => (1 / 2 : ℝ) | some j => symBoolStep (τ j) (τ i)) else 0 := by
  classical
  let S₀ : Finset S := Finset.univ.image vec
  let e₀ : Fin k ≃ {s : S // s ∈ S₀} := Equiv.ofBijective
    (fun i ↦ ⟨vec i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun ⟨_, hs⟩ ↦ by rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
  let g (τ : Fin k → Bool) (i : Fin k) : ℝ := if i = 0 then (if τ 0 = true then 1 else 0)
    else match p_idx i with | none => 1 / 2 | some j => symBoolStep (τ j) (τ i)
  let eS : S ≃ {s : S // s ∈ S₀} ⊕ {s : S // s ∉ S₀} :=
    ⟨fun s ↦ if h : s ∈ S₀ then .inl ⟨s, h⟩ else .inr ⟨s, h⟩, Sum.elim Subtype.val Subtype.val,
      fun s ↦ by by_cases h : s ∈ S₀ <;> simp [h],
      fun x ↦ by rcases x with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]⟩
  have hprod : ∀ ω : S → Bool, interventionalJointDist D (boolCPT D par) (vec 0) true ω =
      (∏ i : Fin k, g (fun j ↦ ω (e₀ j).1) i) * ∏ _ : {s : S // s ∉ S₀}, (1 / 2 : ℝ) := by
    intro ω; rw [interventionalJointDist_apply, bayesianJointDist_apply]
    let F (v : S) := interveneCPT (α := fun _ : S ↦ Bool) D (boolCPT D par)
      (vec 0) true v (fun w ↦ ω w.1) (ω v)
    rw [Fintype.prod_equiv eS _ (fun s ↦ Sum.elim (fun v ↦ F v.1) (fun v ↦ F v.1) s)
      (fun s ↦ by by_cases h : s ∈ S₀ <;> simp [eS, F, h]), Fintype.prod_sum_type]; congr 1
    · rw [← Fintype.prod_equiv e₀ _ _ fun _ ↦ rfl]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      change F (vec i) = g (fun j ↦ ω (vec j)) i
      by_cases hi : i = 0
      · subst hi; simp only [F, g, ↓reduceIte]; by_cases hω : ω (vec 0) = true <;> simp [hω]
      · simp only [F]
        rw [interveneCPT_of_ne (α := fun _ : S ↦ Bool) D _ (hinj.ne hi) true _ (ω (vec i)),
          boolCPT_eval, hpar i hi]; dsimp [g]; rw [ite_eq_right hi]; cases p_idx i <;> rfl
    · refine Finset.prod_congr rfl fun v _ ↦ ?_; simp only [Sum.elim_inr, F]
      have hne : v.1 ≠ vec 0 := fun h ↦ v.2 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0))
      rw [interveneCPT_of_ne (α := fun _ : S ↦ Bool) D _ hne true _ (ω v.1), boolCPT_eval,
        hnone v.1 fun i hi ↦ v.2 (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))]; rfl
  rw [cylinderMarginal_eq_sum]
  have hif (ω : S → Bool) : (if ∀ v ∈ ({vec i_y} : Set S),
        ω v = singletonConfig (α := fun _ : S ↦ Bool) (vec i_y) true v then
      interventionalJointDist D (boolCPT D par) (vec 0) true ω else 0) =
      (if (fun j ↦ ω (e₀ j).1) i_y = true then
        ∏ i : Fin k, g (fun j ↦ ω (e₀ j).1) i else 0) * ∏ _ : {s : S // s ∉ S₀}, (1 / 2 : ℝ) := by
    have h_ev : (∀ v ∈ ({vec i_y} : Set S), ω v = singletonConfig (α := fun _ : S ↦ Bool)
        (vec i_y) true v) ↔ ω (e₀ i_y).1 = true := by change _ ↔ ω (vec i_y) = true; simp
    rw [ite_congr (propext h_ev) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    by_cases hω : ω (e₀ i_y).1 = true
    · simp only [hω, ↓reduceIte, hprod ω]
    · simp only [hω, Bool.false_eq_true, ↓reduceIte, zero_mul]
  simp_rw [hif]
  exact sum_pi_bool_factor_core S₀ e₀ fun τ ↦ if τ i_y = true then ∏ i : Fin k, g τ i else 0

private noncomputable def vecPar {S : Type*} [DecidableEq S] {D : Digraph S} {k : ℕ}
    (vec : Fin k → S) (p : Fin k → Option (Fin k))
    (hp : ∀ i j, p i = some j → D.Adj (vec j) (vec i)) (s : S) : Option (D.inNeighborSet s) :=
  if h : ∃ i, vec i = s then
    if hm : (p h.choose).isSome then
      some ⟨vec ((p h.choose).get hm), Digraph.mem_inNeighborSet_iff.mpr
        (by have ha := hp _ _ (Option.some_get hm).symm; rwa [h.choose_spec] at ha)⟩
    else none
  else none

private lemma vecPar_none {S : Type*} [DecidableEq S] {D : Digraph S} {k : ℕ} (vec : Fin k → S)
    (p : Fin k → Option (Fin k)) (hp : ∀ i j, p i = some j → D.Adj (vec j) (vec i)) {s : S}
    (hs : ∀ i, vec i ≠ s) : vecPar vec p hp s = none := by
  dsimp [vecPar]; exact dite_eq_right_iff.mpr fun ⟨i, hi⟩ ↦ (hs i hi).elim

private lemma vecPar_vec {S : Type*} [DecidableEq S] {D : Digraph S} {k : ℕ} (vec : Fin k → S)
    (hinj : Injective vec) (p : Fin k → Option (Fin k))
    (hp : ∀ i j, p i = some j → D.Adj (vec j) (vec i)) (i : Fin k) :
    Option.map Subtype.val (vecPar vec p hp (vec i)) = Option.map vec (p i) := by
  dsimp [vecPar]; rw [dite_eq_left_of_eq_true (eq_true ⟨i, rfl⟩)]
  have hc : (⟨i, rfl⟩ : ∃ m, vec m = vec i).choose = i :=
    hinj (⟨i, rfl⟩ : ∃ m, vec m = vec i).choose_spec
  cases hpi : p i with
  | none => rw [dite_eq_right_of_eq_false (eq_false (by rw [hc, hpi]; simp))]; simp
  | some j =>
    have ht : (p (⟨i, rfl⟩ : ∃ m, vec m = vec i).choose).isSome = true := by rw [hc, hpi]; rfl
    rw [dite_eq_left_of_eq_true (eq_true ht)]; simp only [Option.map_some]
    exact congrArg (some ∘ vec) (Option.some.inj ((Option.some_get ht).trans (by rw [hc, hpi])))

private lemma boolSwap_chain_marginal_eq {S : Type*} [Fintype S] {D₁ D₂ : Digraph S}
    {k : ℕ} [NeZero k] (hk : 1 < k) (vec : Fin k → S) (hinj : Injective vec)
    (hba₁ : D₁.Adj (vec ⟨1, hk⟩) (vec 0)) (hab₂ : D₂.Adj (vec 0) (vec ⟨1, hk⟩))
    (hchain₁ : ∀ i : Fin k, 1 < i.1 → D₁.Adj (vec ⟨i.1 - 1, by omega⟩) (vec i))
    (hchain₂ : ∀ i : Fin k, 1 < i.1 → D₂.Adj (vec ⟨i.1 - 1, by omega⟩) (vec i)) (i_y : Fin k)
    (hne_marg :
      (∑ τ : Fin k → Bool, if τ i_y = true then ∏ i : Fin k,
        (if i.1 = 0 then (if τ 0 = true then 1 else 0)
         else if 1 < i.1 then symBoolStep (τ ⟨i.1 - 1, by omega⟩) (τ i) else 1 / 2) else 0) ≠
      (∑ τ : Fin k → Bool, if τ i_y = true then ∏ i : Fin k,
        (if i.1 = 0 then (if τ 0 = true then 1 else 0)
         else if i.1 = 1 then symBoolStep (τ 0) (τ i)
         else symBoolStep (τ ⟨i.1 - 1, by omega⟩) (τ i)) else 0)) :
    ∃ (K₁ : ∀ s, (∀ _ : D₁.inNeighborSet s, Bool) → Bool → ℝ)
      (K₂ : ∀ s, (∀ _ : D₂.inNeighborSet s, Bool) → Bool → ℝ),
      IsCondProbTableFamily (α := fun _ : S ↦ Bool) D₁ K₁ ∧
      IsCondProbTableFamily (α := fun _ : S ↦ Bool) D₂ K₂ ∧
      (∀ ω, 0 < bayesianJointDist (α := fun _ : S ↦ Bool) D₁ K₁ ω) ∧
      (∀ ω, 0 < bayesianJointDist (α := fun _ : S ↦ Bool) D₂ K₂ ω) ∧
      bayesianJointDist (α := fun _ : S ↦ Bool) D₁ K₁ =
        bayesianJointDist (α := fun _ : S ↦ Bool) D₂ K₂ ∧
      cylinderMarginal (interventionalJointDist (α := fun _ : S ↦ Bool) D₁ K₁ (vec 0) true)
          {vec i_y} (singletonConfig (α := fun _ : S ↦ Bool) (vec i_y) true) ≠
        cylinderMarginal (interventionalJointDist (α := fun _ : S ↦ Bool) D₂ K₂ (vec 0) true)
          {vec i_y} (singletonConfig (α := fun _ : S ↦ Bool) (vec i_y) true) := by
  classical
  let p₁ : Fin k → Option (Fin k) :=
    fun i ↦ if i = 0 then some ⟨1, hk⟩ else if 1 < i.1 then some ⟨i.1 - 1, by omega⟩ else none
  let p₂ : Fin k → Option (Fin k) :=
    fun i ↦ if i = ⟨1, hk⟩ then some 0 else if 1 < i.1 then some ⟨i.1 - 1, by omega⟩ else none
  have hp₁ : ∀ i j, p₁ i = some j → D₁.Adj (vec j) (vec i) := fun i j h ↦ by
    dsimp [p₁] at h
    split_ifs at h with h0 h1 <;> cases h <;> [exact h0 ▸ hba₁; exact hchain₁ i h1]
  have hp₂ : ∀ i j, p₂ i = some j → D₂.Adj (vec j) (vec i) := fun i j h ↦ by
    dsimp [p₂] at h
    split_ifs at h with h1 hgt <;> cases h <;> [exact h1 ▸ hab₂; exact hchain₂ i hgt]
  let par₁ := vecPar vec p₁ hp₁; let par₂ := vecPar vec p₂ hp₂
  have h1_none : par₁ (vec ⟨1, hk⟩) = none := by
    rw [← Option.map_eq_none_iff (f := Subtype.val), vecPar_vec _ hinj]; simp [p₁]
  have h2_none : par₂ (vec 0) = none := by
    rw [← Option.map_eq_none_iff (f := Subtype.val), vecPar_vec _ hinj]; simp [p₂]
  refine ⟨boolCPT D₁ par₁, boolCPT D₂ par₂, isCondProbTableFamily_boolCPT D₁ par₁,
    isCondProbTableFamily_boolCPT D₂ par₂, bayesianJointDist_boolCPT_pos D₁ par₁,
    bayesianJointDist_boolCPT_pos D₂ par₂, ?_, ?_⟩
  · refine boolCPT_joint_eq_of_swap par₁ par₂ (hinj.ne (by simp [Fin.ext_iff]))
      (by rw [vecPar_vec _ hinj]; simp [p₁]) h1_none
      (by rw [vecPar_vec _ hinj]; simp [p₂]) h2_none fun s hs0 hs1 ↦ ?_
    by_cases hs : ∃ i, vec i = s
    · rcases hs with ⟨i, rfl⟩; dsimp [par₁, par₂]; rw [vecPar_vec _ hinj, vecPar_vec _ hinj]
      have hi0 : i ≠ 0 := fun h ↦ hs0 (congrArg vec h)
      have hi1 : i ≠ ⟨1, hk⟩ := fun h ↦ hs1 (congrArg vec h)
      simp [p₁, p₂, hi0, hi1]
    · dsimp [par₁, par₂]
      rw [vecPar_none _ _ _ fun i h ↦ hs ⟨i, h⟩, vecPar_none _ _ _ fun i h ↦ hs ⟨i, h⟩]; rfl
  · let q₁ : Fin k → Option (Fin k) := fun i ↦ if 1 < i.1 then some ⟨i.1 - 1, by omega⟩ else none
    have hm1 := interventional_marginal_boolCPT_vec D₁ par₁ vec hinj i_y
      (fun _ ↦ vecPar_none _ _ _) q₁ fun i hi ↦ by
        dsimp [par₁]; rw [vecPar_vec _ hinj]; simp [p₁, q₁, hi]
    have hm2 := interventional_marginal_boolCPT_vec D₂ par₂ vec hinj i_y
      (fun _ ↦ vecPar_none _ _ _) p₂ fun i _ ↦ vecPar_vec _ hinj _ _ i
    rw [hm1, hm2]; intro heq; apply hne_marg; convert heq using 3
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have : i = 0 ↔ i.1 = 0 := Fin.ext_iff; simp only [this, q₁]; split_ifs <;> rfl
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have h0 : i = 0 ↔ i.1 = 0 := Fin.ext_iff; have h1 : i = ⟨1, hk⟩ ↔ i.1 = 1 := Fin.ext_iff
      simp only [h0, h1, p₂]; split_ifs <;> first | rfl | omega

private lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) : (∑ τ : Fin 3 → Bool, f τ) =
    ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
  rw [← Equiv.sum_comp ⟨fun ⟨a, b, c⟩ ↦ ![a, b, c], fun τ ↦ (τ 0, τ 1, τ 2),
    fun ⟨_, _, _⟩ ↦ rfl, fun τ ↦ funext fun i ↦ by fin_cases i <;> rfl⟩ f]
  simp only [Fintype.sum_prod_type]; rfl

private lemma sum_fin4_bool (f : (Fin 4 → Bool) → ℝ) : (∑ τ : Fin 4 → Bool, f τ) =
    ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, f ![a, b, c, d] := by
  rw [← Equiv.sum_comp ⟨fun ⟨a, b, c, d⟩ ↦ ![a, b, c, d], fun τ ↦ (τ 0, τ 1, τ 2, τ 3),
    fun ⟨_, _, _, _⟩ ↦ rfl, fun τ ↦ funext fun i ↦ by fin_cases i <;> rfl⟩ f]
  simp only [Fintype.sum_prod_type]; rfl

end ApplicationHelpers

/-! ### Section 2: Nephrology -/
section Nephrology

/-- Summary causal graph for the nephrology application (`0 = Creatinine`, `1 = Hypertension`,
bidirected `0 ↔ 1`, no self-loops). -/
def nephrologySCG : Digraph (Fin 2) where Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)

/-- Definitional unfolding of `nephrologySCG`. -/
theorem nephrologySCG_def :
    nephrologySCG = ⟨fun u v : Fin 2 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)⟩ := by rfl

/-- Adjacency characterization for `nephrologySCG`. -/
@[simp, grind =] theorem nephrologySCG_adj (u v : Fin 2) :
    nephrologySCG.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by rfl

/-- Identifiability of `(Creatinine, Hypertension)` (`0 → 1`) at lag `1` in the nephrology SCG
(standard Lean axioms). -/
theorem nephrology_01_identifiable (γmax : ℕ) (t : ℤ) :
    (1 ≤ γmax → ∃ Gf : FTCG (Fin 2), IsCandidateFTCGOfSCG nephrologySCG γmax Gf) ∧
      IsSCGIdentifiableCond nephrologySCG (x := (0 : Fin 2)) (y := 1) (by decide) 1 ∧
      IsBackdoorOverCandidates (IsCandidateFTCGOfSCG nephrologySCG γmax) 0 1 t 1
        (adjustmentSetA nephrologySCG γmax 0 t 1 : Set (Fin 2 × ℤ)) ∧
      IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfSCG nephrologySCG γmax) 0 1 t 1
        (adjustmentSetA nephrologySCG γmax 0 t 1) ∧
      IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfSCG nephrologySCG γmax) 0 1 t 1 :=
  fin2_scg_identifiable_lag1 (G := nephrologySCG) (by decide) (by simp) (by simp) γmax t

/-- Identifiability of `(Hypertension, Creatinine)` (`1 → 0`) at lag `1` in the nephrology SCG
(standard Lean axioms). -/
theorem nephrology_10_identifiable (γmax : ℕ) (t : ℤ) :
    (1 ≤ γmax → ∃ Gf : FTCG (Fin 2), IsCandidateFTCGOfSCG nephrologySCG γmax Gf) ∧
      IsSCGIdentifiableCond nephrologySCG (x := (1 : Fin 2)) (y := 0) (by decide) 1 ∧
      IsBackdoorOverCandidates (IsCandidateFTCGOfSCG nephrologySCG γmax) 1 0 t 1
        (adjustmentSetA nephrologySCG γmax 1 t 1 : Set (Fin 2 × ℤ)) ∧
      IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfSCG nephrologySCG γmax) 1 0 t 1
        (adjustmentSetA nephrologySCG γmax 1 t 1) ∧
      IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfSCG nephrologySCG γmax) 1 0 t 1 :=
  fin2_scg_identifiable_lag1 (G := nephrologySCG) (by decide) (by simp) (by simp) γmax t

end Nephrology

/-! ### Section 3: Finance -/
section Finance

/-- Summary causal graph for the finance application (`0 = MTF`, `1 = NUAW`, `0 ↔ 1`, and
self-loop `0 → 0`). -/
def financeSCG : Digraph (Fin 2) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 0)

/-- Definitional unfolding of `financeSCG`. -/
theorem financeSCG_def : financeSCG =
    ⟨fun u v : Fin 2 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 0)⟩ := by rfl

/-- Adjacency characterization for `financeSCG`. -/
@[simp, grind =] theorem financeSCG_adj (u v : Fin 2) :
    financeSCG.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 0) := by rfl

/-- Identifiability of `(MTF, NUAW)` (`0 → 1`) at lag `1` in the finance SCG
(standard Lean axioms). -/
theorem finance_01_identifiable (γmax : ℕ) (t : ℤ) :
    (1 ≤ γmax → ∃ Gf : FTCG (Fin 2), IsCandidateFTCGOfSCG financeSCG γmax Gf) ∧
      IsSCGIdentifiableCond financeSCG (x := (0 : Fin 2)) (y := 1) (by decide) 1 ∧
      IsBackdoorOverCandidates (IsCandidateFTCGOfSCG financeSCG γmax) 0 1 t 1
        (adjustmentSetA financeSCG γmax 0 t 1 : Set (Fin 2 × ℤ)) ∧
      IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfSCG financeSCG γmax) 0 1 t 1
        (adjustmentSetA financeSCG γmax 0 t 1) ∧
      IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfSCG financeSCG γmax) 0 1 t 1 :=
  fin2_scg_identifiable_lag1 (G := financeSCG) (by decide) (by simp) (by simp) γmax t

/-- For `(NUAW, MTF)` (`1 → 0`), the SCG sufficient identifiability condition fails for every lag
`γ : ℕ` (standard Lean axioms). -/
theorem finance_10_cond_fails (γ : ℕ) :
    ¬ IsSCGIdentifiableCond financeSCG (x := (1 : Fin 2)) (y := 0) (by decide) γ := by
  rw [isSCGIdentifiableCond_iff]; rintro (hnanc | ⟨_, hnot⟩)
  · exact hnanc (mem_ancSet_iff.mpr (.single (.inr (.inl ⟨rfl, rfl⟩))))
  · exact hnot (.inr ⟨[1, 0], (isSigmaActiveEmpty_pair.mpr ⟨by decide, by simp⟩).1,
      (isSigmaActiveEmpty_pair.mpr ⟨by decide, by simp⟩).2, fun _ hv ↦ by simp at hv,
      if hγ : γ = 1 then .inr (.inr ⟨rfl, hγ,
        hasCycleThroughNonPair_iff_adj_self_or_exists_ne.mpr (.inl (by simp))⟩)
      else .inr (.inl ⟨rfl, hγ⟩)⟩)

private def financeCandFTCG1 : FTCG (Fin 2) :=
  lag1FTCG (fun u v : Fin 2 ↦ u = 0 ∧ v = 1)
    (fun u v : Fin 2 ↦ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 0))
    Fin.val 1 (fun v ↦ Nat.le_of_lt_succ v.isLt) (fun _ _ ⟨h1, h2⟩ ↦ by simp [h1, h2])

private def financeCandFTCG2 : FTCG (Fin 2) :=
  lag1FTCG (fun u v : Fin 2 ↦ u = 1 ∧ v = 0)
    (fun u v : Fin 2 ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 0))
    (fun v : Fin 2 ↦ if v = 0 then 1 else 0) 1
    (fun v ↦ by fin_cases v <;> simp) (fun _ _ ⟨h1, h2⟩ ↦ by simp [h1, h2])

private lemma financeCandFTCG1_isCand : IsCandidateFTCGOfSCG financeSCG 1 financeCandFTCG1 :=
  lag1FTCG_isCand financeSCG _ _ _ _ _ _ financeSCG_adj

private lemma financeCandFTCG2_isCand : IsCandidateFTCGOfSCG financeSCG 1 financeCandFTCG2 :=
  lag1FTCG_isCand financeSCG _ _ _ _ _ _ fun u v ↦ by simp only [financeSCG_adj]; tauto

/-- Non-identifiability of `(NUAW, MTF)` (`1 → 0`) at lag `1` (`γmax = 1`) in the finance SCG: no
universal backdoor adjustment set exists and `P(0_t | do(1_{t-1}))` is not do-free identifiable
(standard Lean axioms). -/
theorem finance_10_lag_one_not_identifiable (t : ℤ) :
    (∃ Gf₁ Gf₂ : FTCG (Fin 2), IsCandidateFTCGOfSCG financeSCG 1 Gf₁ ∧
        IsCandidateFTCGOfSCG financeSCG 1 Gf₂ ∧ Gf₁ ≠ Gf₂) ∧
      (¬ ∃ Z : Set (Fin 2 × ℤ),
        IsBackdoorOverCandidates (IsCandidateFTCGOfSCG financeSCG 1) 1 0 t 1 Z) ∧
      ¬ IsDoFreeIdentifiable.{0} (IsCandidateFTCGOfSCG financeSCG 1) 1 0 t 1 := by
  refine ⟨⟨financeCandFTCG1, financeCandFTCG2, financeCandFTCG1_isCand, financeCandFTCG2_isCand,
      fun h ↦ by
        have h1 : financeCandFTCG1.graph.Adj (0, 0) (1, 0) := .inl ⟨rfl, rfl, rfl⟩
        rw [h] at h1
        rcases h1 with ⟨_, h0, _⟩ | ⟨_, _⟩ <;> [exact absurd h0 (by decide); omega]⟩, ?_, ?_⟩
  · rintro ⟨Z, hZ⟩
    let w : (financeCandFTCG1.graph.deleteOutEdges {(1, t - ((1 : ℕ) : ℤ))}).SignedWalk
        (1, t - ((1 : ℕ) : ℤ)) (0, t) :=
      .consBwd (v := (0, t - ((1 : ℕ) : ℤ))) ⟨by simp, .inl ⟨rfl, rfl, rfl⟩⟩
        (.consFwd (v := (0, t)) ⟨by simp, .inr ⟨by omega, .inr ⟨rfl, rfl⟩⟩⟩ .nil)
    have hw : w.IsActive ∅ := ⟨Set.notMem_empty _, Set.notMem_empty _, Set.notMem_empty _⟩
    have hdesc : ∀ v ∈ w.support, v ∈ financeCandFTCG1.graph.descendantSet {(1, t - (1 : ℕ))} ∨
        v ∈ financeCandFTCG2.graph.descendantSet {(1, t - (1 : ℕ))} := fun v hv ↦ by
      rw [show w.support = [(1, t - ((1 : ℕ) : ℤ)), (0, t - ((1 : ℕ) : ℤ)), (0, t)] from rfl]
        at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;>
        [exact .inl ⟨(1, t - 1), rfl, .refl⟩;
         exact .inr ⟨(1, t - 1), rfl, .single (.inl ⟨rfl, rfl, rfl⟩)⟩;
         exact .inl ⟨(1, t - 1), rfl, .single (.inr ⟨by omega, .inl ⟨rfl, rfl⟩⟩)⟩]
    exact not_isBackdoorOverCandidates_of_two_candidates financeCandFTCG1_isCand
      financeCandFTCG2_isCand w hw hdesc hZ
  · refine not_isDoFreeIdentifiable_of_equal_joint financeCandFTCG1_isCand
      financeCandFTCG2_isCand fun R hxR hyR ↦ ?_
    let S : Finset (Fin 2 × ℤ) := insert (0, t - 1) R
    have hRS : R ⊆ S := Finset.subset_insert _ _
    let vec : Fin 3 → S := ![⟨(1, t - (1 : ℕ)), hRS hxR⟩,
      ⟨(0, t - 1), Finset.mem_insert_self _ _⟩, ⟨(0, t), hRS hyR⟩]
    have hinj : Injective vec := by
      intro i j hij; have h := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> simp [vec] at h <;> first | rfl | omega
    obtain ⟨K₁, K₂, hK₁, hK₂, hp₁, hp₂, heq, hne⟩ := boolSwap_chain_marginal_eq (k := 3)
      (D₁ := financeCandFTCG1.graph.induce ↑S) (D₂ := financeCandFTCG2.graph.induce ↑S)
      (by decide) vec hinj (Digraph.induce_adj.mpr (.inl ⟨rfl, rfl, rfl⟩))
      (Digraph.induce_adj.mpr (.inl ⟨rfl, rfl, rfl⟩))
      (fun i hi ↦ by fin_cases i <;> [exact absurd hi (by decide); exact absurd hi (by decide);
        exact Digraph.induce_adj.mpr (.inr ⟨by simp [vec], .inr ⟨rfl, rfl⟩⟩)])
      (fun i hi ↦ by fin_cases i <;> [exact absurd hi (by decide); exact absurd hi (by decide);
        exact Digraph.induce_adj.mpr (.inr ⟨by simp [vec], .inr ⟨rfl, rfl⟩⟩)])
      2 (by rw [sum_fin3_bool, sum_fin3_bool]; simp [Fin.prod_univ_three, symBoolStep]; norm_num)
    exact ⟨true, true, S, hRS, K₁, K₂, hK₁, hK₂, hp₁, hp₂, heq, fun _ _ ↦ hne⟩

end Finance

/-! ### Section 4: System Monitoring -/
section SystemMonitoring

/-- Summary causal graph for the IT system monitoring application (`0 = NetInG`,
`1 = NbProcessHttp`, `2 = NbProcessPhp`, `3 = NCM`, `4 = CpuHttp`, `5 = CpuPhp`, `6 = DiskW`,
`7 = CpuG`), with the exact 11 directed edges and all 8 self-loops. -/
def systemMonitoringSCG : Digraph (Fin 8) where
  Adj u v := u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨
    (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 5) ∨ (u = 3 ∧ v = 6) ∨
    (u = 4 ∧ v = 7) ∨ (u = 5 ∧ v = 7) ∨ (u = 3 ∧ v = 7) ∨ (u = 6 ∧ v = 7)

/-- Definitional unfolding of `systemMonitoringSCG`. -/
theorem systemMonitoringSCG_def : systemMonitoringSCG = ⟨fun u v : Fin 8 ↦
    u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨
    (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 5) ∨ (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 7) ∨
    (u = 5 ∧ v = 7) ∨ (u = 3 ∧ v = 7) ∨ (u = 6 ∧ v = 7)⟩ := by rfl

/-- Adjacency characterization for `systemMonitoringSCG`. -/
@[simp, grind =] theorem systemMonitoringSCG_adj (u v : Fin 8) :
    systemMonitoringSCG.Adj u v ↔ u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨
      (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3) ∨ (u = 2 ∧ v = 5) ∨
      (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 7) ∨ (u = 5 ∧ v = 7) ∨ (u = 3 ∧ v = 7) ∨
      (u = 6 ∧ v = 7) := by rfl

private lemma systemMonitoring_le_of_reflTransGen {a b : Fin 8}
    (h : ReflTransGen systemMonitoringSCG.Adj a b) : a ≤ b := by
  have hstep : ∀ x y : Fin 8, systemMonitoringSCG.Adj x y → x ≤ y := by
    simp only [systemMonitoringSCG_adj]; decide
  induction h with | refl => exact le_rfl | tail _ hadj ih => exact ih.trans (hstep _ _ hadj)

private lemma systemMonitoring_no_cycleGt {u v : Fin 8} (huv : u ≠ v) :
    ¬ HasCycleGtThrough (systemMonitoringSCG.induce {w | w ≠ v}) ⟨u, huv⟩ := by
  have hval : ∀ {a b : {w : Fin 8 // w ≠ v}},
      ReflTransGen (systemMonitoringSCG.induce {w | w ≠ v}).Adj a b → a.1 ≤ b.1 := fun h ↦
    systemMonitoring_le_of_reflTransGen <| by
      induction h with
      | refl => exact .refl | tail _ ha ih => exact ih.tail (Digraph.induce_adj.mp ha)
  rw [hasCycleGtThrough_iff_exists_ne_transGen]; rintro ⟨w, hwne, huw, hwu⟩
  exact hwne (Subtype.ext (le_antisymm (hval hwu.to_reflTransGen) (hval huw.to_reflTransGen)))

private lemma systemMonitoring_no_backdoor_desc {u v : Fin 8}
    (huanc : u ∈ ancSet systemMonitoringSCG v) {πs : List (Fin 8)}
    (hbd : IsBackdoorPath systemMonitoringSCG u v πs)
    (hdesc : ∀ z ∈ πs.tail.dropLast, z ∈ descSet systemMonitoringSCG u) : False := by
  rw [isBackdoorPath_iff, isVertexPath_iff] at hbd
  rcases hbd with ⟨⟨hnd, _, hlast, _⟩, w, l', rfl, hwu⟩
  have hlt : w < u := lt_of_le_of_ne (systemMonitoring_le_of_reflTransGen (.single hwu))
    fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
  rcases l' with _ | ⟨z, r⟩
  · have : w = v := by simpa using hlast
    have : u ≤ v := systemMonitoring_le_of_reflTransGen (mem_ancSet_iff.mp huanc); omega
  · have : u ≤ w := systemMonitoring_le_of_reflTransGen (mem_descSet_iff.mp
      (hdesc w (by simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil z r)]))); omega

/-- Universal identifiability between every pair of distinct variables `(u, v)` at every lag
`γ : ℕ` in the system monitoring SCG (standard Lean axioms). -/
theorem systemMonitoring_all_pairs_identifiable {u v : Fin 8} (huv : u ≠ v) (γmax : ℕ) (t : ℤ)
    (γ : ℕ) :
    (1 ≤ γmax → ∃ Gf : FTCG (Fin 8), IsCandidateFTCGOfSCG systemMonitoringSCG γmax Gf) ∧
      IsSCGIdentifiableCond systemMonitoringSCG huv γ ∧
      IsBackdoorOverCandidates (IsCandidateFTCGOfSCG systemMonitoringSCG γmax) u v t γ
        (adjustmentSetA systemMonitoringSCG γmax u t γ : Set (Fin 8 × ℤ)) ∧
      IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfSCG systemMonitoringSCG γmax) u v t γ
        (adjustmentSetA systemMonitoringSCG γmax u t γ) ∧
      IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfSCG systemMonitoringSCG γmax) u v t γ := by
  have hcond : IsSCGIdentifiableCond systemMonitoringSCG huv γ := by
    rw [isSCGIdentifiableCond_iff]
    by_cases hanc : u ∈ ancSet systemMonitoringSCG v
    · refine .inr ⟨hanc, not_or.mpr ⟨fun h ↦ systemMonitoring_no_cycleGt huv h.2, ?_⟩⟩
      rintro ⟨πs, hbd, _, hdesc, _⟩; exact systemMonitoring_no_backdoor_desc hanc hbd hdesc
    · exact .inl hanc
  exact ⟨exists_candidateFTCGOfSCG systemMonitoringSCG γmax, hcond, scg_identifiable hcond⟩

/-- Identifiability of `(NetInG, CpuG)` (`0 → 7`) for every lag `γ : ℕ` in the system monitoring
SCG, with `0 ∈ ancSet systemMonitoringSCG 7` (standard Lean axioms). -/
theorem systemMonitoring_netIn_cpu_identifiable (γmax : ℕ) (t : ℤ) (γ : ℕ) :
    (0 : Fin 8) ∈ ancSet systemMonitoringSCG 7 ∧
      (1 ≤ γmax → ∃ Gf : FTCG (Fin 8), IsCandidateFTCGOfSCG systemMonitoringSCG γmax Gf) ∧
      IsSCGIdentifiableCond systemMonitoringSCG (x := (0 : Fin 8)) (y := 7) (by decide) γ ∧
      IsBackdoorOverCandidates (IsCandidateFTCGOfSCG systemMonitoringSCG γmax) 0 7 t γ
        (adjustmentSetA systemMonitoringSCG γmax 0 t γ : Set (Fin 8 × ℤ)) ∧
      IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfSCG systemMonitoringSCG γmax) 0 7 t γ
        (adjustmentSetA systemMonitoringSCG γmax 0 t γ) ∧
      IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfSCG systemMonitoringSCG γmax) 0 7 t γ :=
  ⟨mem_ancSet_iff.mpr (.head (b := (3 : Fin 8)) (by simp) (.single (by simp))),
    systemMonitoring_all_pairs_identifiable (by decide) γmax t γ⟩

end SystemMonitoring

/-! ### Section 5: Thermoregulation -/
section Thermoregulation

/-- The five temperature nodes in the apartment thermoregulation SCG. -/
inductive Room : Type | Outside | LivingRoom | Kitchen | Bathroom | Office
  deriving DecidableEq, Repr

/-- Finite type instance for `Room`. -/
instance instFintypeRoom : Fintype Room :=
  Fintype.ofEquiv (Fin 5)
    ⟨fun | 0 => .Outside | 1 => .LivingRoom | 2 => .Kitchen | 3 => .Bathroom | 4 => .Office,
     fun | .Outside => 0 | .LivingRoom => 1 | .Kitchen => 2 | .Bathroom => 3 | .Office => 4,
     fun i ↦ by fin_cases i <;> rfl, fun r ↦ by cases r <;> rfl⟩

/-- Nonempty instance for `Room`. -/
instance instNonemptyRoom : Nonempty Room := ⟨.Outside⟩

/-- Summary causal graph for the thermoregulation application (`Outside → {LivingRoom, Kitchen,
Bathroom}`, `LivingRoom → Office`, `LivingRoom ↔ Kitchen`, `LivingRoom ↔ Bathroom`, and self-loops
on all 5 vertices). -/
def thermoregulationSCG : Digraph Room where
  Adj u v := u = v ∨
    (u = .Outside ∧ (v = .LivingRoom ∨ v = .Kitchen ∨ v = .Bathroom)) ∨
    (u = .LivingRoom ∧ (v = .Office ∨ v = .Kitchen ∨ v = .Bathroom)) ∨
    (v = .LivingRoom ∧ (u = .Kitchen ∨ u = .Bathroom))

/-- Definitional unfolding of `thermoregulationSCG`. -/
theorem thermoregulationSCG_def : thermoregulationSCG = ⟨fun u v : Room ↦ u = v ∨
    (u = .Outside ∧ (v = .LivingRoom ∨ v = .Kitchen ∨ v = .Bathroom)) ∨
    (u = .LivingRoom ∧ (v = .Office ∨ v = .Kitchen ∨ v = .Bathroom)) ∨
    (v = .LivingRoom ∧ (u = .Kitchen ∨ u = .Bathroom))⟩ := by rfl

/-- Adjacency characterization for `thermoregulationSCG`. -/
@[simp, grind =] theorem thermoregulationSCG_adj (u v : Room) :
    thermoregulationSCG.Adj u v ↔ u = v ∨
      (u = .Outside ∧ (v = .LivingRoom ∨ v = .Kitchen ∨ v = .Bathroom)) ∨
      (u = .LivingRoom ∧ (v = .Office ∨ v = .Kitchen ∨ v = .Bathroom)) ∨
      (v = .LivingRoom ∧ (u = .Kitchen ∨ u = .Bathroom)) := by rfl

/-- Refutation of the claim that `Cycles(LivingRoom, G \ {Office}) = ∅`: `[LivingRoom, Kitchen]`
is a length-`2` directed cycle through `LivingRoom` in `thermoregulationSCG \ {Office}`
(standard Lean axioms). -/
theorem thermoregulation_hasCycleGt :
    HasCycleGtThrough (thermoregulationSCG.induce {v | v ≠ .Office}) ⟨.LivingRoom, by decide⟩ ∧
      HasCycleThrough (thermoregulationSCG.induce {v | v ≠ .Office})
        ⟨.LivingRoom, by decide⟩ := by
  let a : {v : Room // v ≠ .Office} := ⟨.LivingRoom, by decide⟩
  let b : {v : Room // v ≠ .Office} := ⟨.Kitchen, by decide⟩
  have hcyc : IsDirectedCycleThrough (thermoregulationSCG.induce {v | v ≠ .Office}) a [a, b] :=
    isDirectedCycleThrough_iff.mpr ⟨⟨by simp, by simp [a, b], List.isChain_cons_cons.mpr
      ⟨by simp [a, b], List.isChain_singleton b⟩, by simp [a, b]⟩, List.mem_cons_self⟩
  exact ⟨hasCycleGtThrough_iff.mpr ⟨[a, b], hcyc, le_rfl⟩, hasCycleThrough_iff.mpr ⟨[a, b], hcyc⟩⟩

/-- For every positive lag `γ ≠ 0`, the sufficient SCG identifiability condition fails for
`(LivingRoom, Office)` in `thermoregulationSCG` (standard Lean axioms). -/
theorem thermoregulation_cond_fails_pos {γ : ℕ} (hγ : γ ≠ 0) :
    ¬ IsSCGIdentifiableCond thermoregulationSCG (x := .LivingRoom) (y := .Office)
      (by decide) γ := by
  rw [isSCGIdentifiableCond_iff]; rintro (hnanc | ⟨_, hnot⟩)
  · exact hnanc (mem_ancSet_iff.mpr (.single (by simp)))
  · exact hnot (.inl ⟨hγ, thermoregulation_hasCycleGt.1⟩)

private def thermoBase (u v : Room) : Prop :=
  u = v ∨ (u = .Outside ∧ (v = .LivingRoom ∨ v = .Kitchen ∨ v = .Bathroom)) ∨
    (u = .LivingRoom ∧ v = .Bathroom) ∨ (u = .Bathroom ∧ v = .LivingRoom)

private def thermoCandFTCG1 : FTCG Room :=
  lag1FTCG (fun u v : Room ↦ (u = .LivingRoom ∧ v = .Office) ∨ (u = .Kitchen ∧ v = .LivingRoom))
    (fun u v : Room ↦ thermoBase u v ∨
      (u = .Kitchen ∧ v = .LivingRoom) ∨ (u = .LivingRoom ∧ v = .Kitchen))
    (fun | .Kitchen => 0 | .Outside => 0 | .Bathroom => 0 | .LivingRoom => 1 | .Office => 2) 2
    (fun v ↦ by cases v <;> decide)
    (fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)

private def thermoCandFTCG2 : FTCG Room :=
  lag1FTCG (fun u v : Room ↦ (u = .LivingRoom ∧ v = .Office) ∨ (u = .LivingRoom ∧ v = .Kitchen))
    (fun u v : Room ↦ thermoBase u v ∨ (u = .Kitchen ∧ v = .LivingRoom))
    (fun | .LivingRoom => 0 | .Outside => 0 | .Bathroom => 0 | .Kitchen => 1 | .Office => 1) 1
    (fun v ↦ by cases v <;> decide)
    (fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)

private lemma thermoCandFTCG1_isCand :
    IsCandidateFTCGOfSCG thermoregulationSCG 1 thermoCandFTCG1 :=
  lag1FTCG_isCand thermoregulationSCG _ _ _ _ _ _ fun u v ↦ by
    cases u <;> cases v <;> simp [thermoBase]

private lemma thermoCandFTCG2_isCand :
    IsCandidateFTCGOfSCG thermoregulationSCG 1 thermoCandFTCG2 :=
  lag1FTCG_isCand thermoregulationSCG _ _ _ _ _ _ fun u v ↦ by
    cases u <;> cases v <;> simp [thermoBase]

/-- Lag-`1` non-identifiability for `(LivingRoom, Office)` in `thermoregulationSCG` (`γmax = 1`):
no universal backdoor adjustment set exists and `P(Office_t | do(LivingRoom_{t-1}))` is not
do-free identifiable (standard Lean axioms). -/
theorem thermoregulation_lag_one_not_identifiable (t : ℤ) :
    (∃ Gf₁ Gf₂ : FTCG Room, IsCandidateFTCGOfSCG thermoregulationSCG 1 Gf₁ ∧
        IsCandidateFTCGOfSCG thermoregulationSCG 1 Gf₂ ∧ Gf₁ ≠ Gf₂) ∧
      (¬ ∃ Z : Set (Room × ℤ), IsBackdoorOverCandidates
        (IsCandidateFTCGOfSCG thermoregulationSCG 1) .LivingRoom .Office t 1 Z) ∧
      ¬ IsDoFreeIdentifiable.{0} (IsCandidateFTCGOfSCG thermoregulationSCG 1)
        .LivingRoom .Office t 1 := by
  refine ⟨⟨thermoCandFTCG1, thermoCandFTCG2, thermoCandFTCG1_isCand, thermoCandFTCG2_isCand,
      fun h ↦ by
        have h1 : thermoCandFTCG1.graph.Adj (.Kitchen, 0) (.LivingRoom, 0) :=
          .inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩
        rw [h] at h1; rcases h1 with ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _⟩ <;>
          first | omega | exact absurd h (by decide)⟩, ?_, ?_⟩
  · rintro ⟨Z, hZ⟩
    let w : (thermoCandFTCG1.graph.deleteOutEdges {(.LivingRoom, t - ((1 : ℕ) : ℤ))}).SignedWalk
        (.LivingRoom, t - ((1 : ℕ) : ℤ)) (.Office, t) :=
      .consBwd (v := (.Kitchen, t - ((1 : ℕ) : ℤ))) ⟨by simp, .inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩⟩
        (.consFwd (v := (.LivingRoom, t)) ⟨by simp, .inr ⟨by omega, .inr (.inl ⟨rfl, rfl⟩)⟩⟩
          (.consFwd (v := (.Office, t)) ⟨by simp; omega, .inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩ .nil))
    have hw : w.IsActive ∅ :=
      ⟨Set.notMem_empty _, Set.notMem_empty _, Set.notMem_empty _, Set.notMem_empty _⟩
    have hdesc : ∀ v ∈ w.support,
        v ∈ thermoCandFTCG1.graph.descendantSet {(.LivingRoom, t - (1 : ℕ))} ∨
          v ∈ thermoCandFTCG2.graph.descendantSet {(.LivingRoom, t - (1 : ℕ))} := fun v hv ↦ by
      rw [show w.support = [(.LivingRoom, t - ((1 : ℕ) : ℤ)),
        (.Kitchen, t - ((1 : ℕ) : ℤ)), (.LivingRoom, t), (.Office, t)] from rfl] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      have hl1 : thermoCandFTCG1.graph.Adj (.LivingRoom, t - 1) (.LivingRoom, t) :=
        .inr ⟨by omega, .inl (.inl rfl)⟩
      rcases hv with rfl | rfl | rfl | rfl
      · exact .inl ⟨(.LivingRoom, t - 1), rfl, .refl⟩
      · exact .inr ⟨(.LivingRoom, t - 1), rfl, .single (.inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩)⟩
      · exact .inl ⟨(.LivingRoom, t - 1), rfl, .single hl1⟩
      · exact .inl ⟨(.LivingRoom, t - 1), rfl, .tail (.single hl1) (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩)⟩
    exact not_isBackdoorOverCandidates_of_two_candidates thermoCandFTCG1_isCand
      thermoCandFTCG2_isCand w hw hdesc hZ
  · refine not_isDoFreeIdentifiable_of_equal_joint thermoCandFTCG1_isCand
      thermoCandFTCG2_isCand fun R hxR hyR ↦ ?_
    let S : Finset (Room × ℤ) := insert (.Kitchen, t - 1) (insert (.LivingRoom, t) R)
    have hRS : R ⊆ S := Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)
    let vec : Fin 4 → S := ![⟨(.LivingRoom, t - (1 : ℕ)), hRS hxR⟩,
      ⟨(.Kitchen, t - 1), Finset.mem_insert_self _ _⟩,
      ⟨(.LivingRoom, t), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩,
      ⟨(.Office, t), hRS hyR⟩]
    have hinj : Injective vec := by
      intro i j hij; have h := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> simp [vec] at h <;> first | rfl | omega
    obtain ⟨K₁, K₂, hK₁, hK₂, hp₁, hp₂, heq, hne⟩ := boolSwap_chain_marginal_eq (k := 4)
      (D₁ := thermoCandFTCG1.graph.induce ↑S) (D₂ := thermoCandFTCG2.graph.induce ↑S)
      (by decide) vec hinj (Digraph.induce_adj.mpr (.inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩))
      (Digraph.induce_adj.mpr (.inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩))
      (fun i hi ↦ by fin_cases i <;> [exact absurd hi (by decide); exact absurd hi (by decide);
        exact Digraph.induce_adj.mpr (.inr ⟨by simp [vec], .inr (.inl ⟨rfl, rfl⟩)⟩);
        exact Digraph.induce_adj.mpr (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩)])
      (fun i hi ↦ by fin_cases i <;> [exact absurd hi (by decide); exact absurd hi (by decide);
        exact Digraph.induce_adj.mpr (.inr ⟨by simp [vec], .inr ⟨rfl, rfl⟩⟩);
        exact Digraph.induce_adj.mpr (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩)])
      3 (by rw [sum_fin4_bool, sum_fin4_bool]; simp [Fin.prod_univ_four, symBoolStep]; norm_num)
    exact ⟨true, true, S, hRS, K₁, K₂, hK₁, hK₂, hp₁, hp₂, heq, fun _ _ ↦ hne⟩

private lemma thermoregulation_chain_office : ∀ {a : Room} {l : List Room},
    (a :: l).IsChain (fun u v ↦ thermoregulationSCG.Adj u v ∨ thermoregulationSCG.Adj v u) →
    .LivingRoom ∉ a :: l → (a :: l).getLast? = some .Office → a = .Office
  | _, [], _, _, hlast => by simpa using hlast
  | a, b :: r, hch, hnl, hlast => by
    have hb := thermoregulation_chain_office (List.isChain_cons_cons.mp hch).2
      (fun h ↦ hnl (List.mem_cons_of_mem _ h)) (by simpa using hlast)
    have hadj := (List.isChain_cons_cons.mp hch).1; rw [hb] at hadj
    have ha : a ≠ .LivingRoom := fun h ↦ hnl (h ▸ List.mem_cons_self)
    cases a <;> simp_all

/-- Sharp repair for the thermoregulation SCG: at lag `γ = 0`, `IsSCGIdentifiableCond` holds for
`(LivingRoom, Office)`, so `adjustmentSetA` is a valid adjustment set and `P(Office_t |
do(LivingRoom_t))` is do-free identifiable (standard Lean axioms). -/
theorem thermoregulation_lag_zero_identifiable (γmax : ℕ) (t : ℤ) :
    (1 ≤ γmax → ∃ Gf : FTCG Room, IsCandidateFTCGOfSCG thermoregulationSCG γmax Gf) ∧
      IsSCGIdentifiableCond thermoregulationSCG (x := .LivingRoom) (y := .Office) (by decide) 0 ∧
      IsBackdoorOverCandidates (IsCandidateFTCGOfSCG thermoregulationSCG γmax)
        .LivingRoom .Office t 0
        (adjustmentSetA thermoregulationSCG γmax .LivingRoom t 0 : Set (Room × ℤ)) ∧
      IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfSCG thermoregulationSCG γmax)
        .LivingRoom .Office t 0 (adjustmentSetA thermoregulationSCG γmax .LivingRoom t 0) ∧
      IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfSCG thermoregulationSCG γmax)
        .LivingRoom .Office t 0 := by
  have hcond : IsSCGIdentifiableCond thermoregulationSCG (x := .LivingRoom) (y := .Office)
      (by decide) 0 := by
    rw [isSCGIdentifiableCond_iff]
    refine .inr ⟨mem_ancSet_iff.mpr (.single (by simp)), not_or.mpr ⟨fun h ↦ h.1 rfl, ?_⟩⟩
    rintro ⟨πs, hbd, -⟩; rw [isBackdoorPath_iff, isVertexPath_iff] at hbd
    rcases hbd with ⟨⟨hnd, -, hlast, hch⟩, u, l', rfl, hu⟩
    have : u = .Office := thermoregulation_chain_office (List.isChain_cons_cons.mp hch).2
      (List.nodup_cons.mp hnd).1 (by simpa [List.getLast?_cons_cons] using hlast)
    rw [this] at hu; simp at hu
  exact ⟨exists_candidateFTCGOfSCG thermoregulationSCG γmax, hcond, scg_identifiable hcond⟩

end Thermoregulation

end Papers.arxiv_2310_14691
