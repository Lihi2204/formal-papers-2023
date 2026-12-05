module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Jarosław Błasiok, "Matrix
   Multiplication and Number On the Forehead Communication", arXiv:2302.11476,
   https://arxiv.org/abs/2302.11476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.LovaszSteinCover
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Additive.AP.Three.Behrend
public import Papers.arxiv_2302_11476.Communication
public import Papers.arxiv_2302_11476.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coloring Characterization, Communication Hypergraph, Strassen Subrank, and Symmetry Covering

This module formalizes Sections 2.1, 2.2, 2.4, and 2.7.1 of `arXiv:2302.11476`
(`math.tex:95-169, 199-248, 424-432`):

- `exists_publicCoin_solves_of_isInjectionProblem` (`math.tex:95-100`): every injection problem
  has an `O(1)` public-coin randomized protocol regardless of its promise.
- `commComplexity_eq_clog_chromaticNum` (`thm:coloring-is-communication`, `math.tex:123-133`):
  deterministic communication complexity of any promise injection problem equals
  `⌈log₂ χ(I, P)⌉`, with the upper bound holding already under `π₁`-injectivity.
- `commHypergraphEdges`, `commHypergraphProblem`, `commHypergraph_reindex_eq_nofLift`,
  `commHypergraph_adjTensor_eq_reindex_mm`, and `tendsto_asympZeroOutSubrank_commHypergraph`
  (`def:communication-hypergraph`, Fact, Corollary, `math.tex:148-168`): the CFL83 communication
  hypergraph adjacency tensor is a reindexing of `⟨|Γ|, |Γ|, |Γ|⟩` mapping the diagonal to `Ĩ`
  and hence has maximal asymptotic zeroing-out subrank `|Γ|²`.
- `zeroOutSubrank_mm_ge_of_commComplexity_le` (`fct:qzo-lb`, `math.tex:426-432`): any NOF
  permutation problem of communication complexity `≤ k` yields `Q_zo(⟨N,N,N⟩) ≥ N² · 2^(-k)`.
- `strassen_zeroOutSubrank_mm_lb` and `strassen_zeroOutSubrank_mm_asymptotic` (`[S87]`,
  `math.tex:199-206`): via Behrend's 3-AP-free construction (`Behrend.roth_lower_bound`),
  `Q_zo(⟨N,N,N⟩) ≥ (N² / 9) exp(-4 √(log N)) = N^(2 - o(1))`.
- `TensorAut`, `chromaticNum_le_of_transitive`, `chromaticNum_le_logb_of_transitive`, and
  `lem_coloring_from_symmetry_counterexample_card_one` (`lem:coloring-from-symmetry`,
  `math.tex:209-231`): sharp symmetry-covering bound via `Cslib.exists_cover_card_le_of_const_hit`,
  together with the literal `log₂ |I|` bound for `|I| ≥ 2` and a counterexample at `|I| = 1`.
- `matMul_chromaticNum_le` and `matMul_chromaticNum_asymptotic` (`cor:mat-mult-coloring`,
  `math.tex:233-239`): `χ(⟨N,N,N⟩) ≤ N^(1 + o(1))`.
- `kronecker_mmSet_reindex` (`fct:mat-mult-product`, `math.tex:242-248`): Kronecker product of
  matrix multiplication tensors `⟨p₁,q₁,r₁⟩ ⊗ ⟨p₂,q₂,r₂⟩ ≅ ⟨p₁p₂, q₁q₂, r₁r₂⟩`.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2302_11476

open Finset Filter Topology
open Cslib (Tensor)

/-! ### `O(1)` Public-Coin Randomized Protocol for Injection Problems (`math.tex:95-100`) -/

section PublicCoinInjection

/-- Helper: in the product of finite hash tables `(B → Fin k → Bool) × (C → Fin k → Bool)`,
for distinct `b₁ ≠ b₂ : B`, at most a `2^(-k)` fraction of tables satisfy `hB b₁ = hB b₂`. -/
private theorem card_hash_collision_left {B C : Type*} [Fintype B] [Fintype C] [DecidableEq B]
    [DecidableEq C] (k : ℕ) {b₁ b₂ : B} (hne : b₁ ≠ b₂) :
    2 ^ k * (Finset.univ.filter fun r : (B → Fin k → Bool) × (C → Fin k → Bool) =>
        r.1 b₁ = r.1 b₂).card =
      Fintype.card ((B → Fin k → Bool) × (C → Fin k → Bool)) := by
  classical
  let H := (B → Fin k → Bool) × (C → Fin k → Bool)
  let bad : Finset H := Finset.univ.filter fun r => r.1 b₁ = r.1 b₂
  let flip : (Fin k → Bool) × H → H := fun ⟨δ, hB, hC⟩ =>
    (Function.update hB b₂ (fun i => xor (hB b₂ i) (δ i)), hC)
  have hbij : ((Finset.univ : Finset (Fin k → Bool)) ×ˢ bad).card =
      (Finset.univ : Finset H).card := by
    refine Finset.card_bij (fun p _ => flip p) (fun _ _ => mem_univ _) ?_ ?_
    · rintro ⟨δ₁, hB₁, hC₁⟩ hp₁ ⟨δ₂, hB₂, hC₂⟩ hp₂ hEq
      have hbad₁ : hB₁ b₁ = hB₁ b₂ := (mem_filter.mp (mem_product.mp hp₁).2).2
      have hbad₂ : hB₂ b₁ = hB₂ b₂ := (mem_filter.mp (mem_product.mp hp₂).2).2
      have hBf : Function.update hB₁ b₂ (fun i => xor (hB₁ b₂ i) (δ₁ i)) =
          Function.update hB₂ b₂ (fun i => xor (hB₂ b₂ i) (δ₂ i)) := congrArg Prod.fst hEq
      have hCf : hC₁ = hC₂ := congrArg Prod.snd hEq
      subst hCf
      have hne_eq : ∀ b, b ≠ b₂ → hB₁ b = hB₂ b := fun b hb => by
        have := congrFun hBf b
        simpa [Function.update, hb] using this
      have hb₁_eq : hB₁ b₁ = hB₂ b₁ := hne_eq b₁ hne
      have hb₂_eq : hB₁ b₂ = hB₂ b₂ := hbad₁.symm.trans (hb₁_eq.trans hbad₂)
      have hB_eq : hB₁ = hB₂ := funext fun b => by
        by_cases hb : b = b₂
        · exact hb ▸ hb₂_eq
        · exact hne_eq b hb
      subst hB_eq
      have hδ : δ₁ = δ₂ := funext fun i => by
        have hi := congrFun (congrFun hBf b₂) i
        simp only [Function.update_self] at hi
        revert hi
        cases hB₁ b₂ i <;> cases δ₁ i <;> cases δ₂ i <;> decide
      subst hδ; rfl
    · rintro ⟨hB, hC⟩ _
      let δ : Fin k → Bool := fun i => xor (hB b₁ i) (hB b₂ i)
      let hB' : B → Fin k → Bool := Function.update hB b₂ (hB b₁)
      have hmem : (hB', hC) ∈ bad := by
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        simp [hB', hne]
      refine ⟨(δ, hB', hC), mem_product.mpr ⟨mem_univ _, hmem⟩, ?_⟩
      dsimp only [flip]
      refine Prod.ext ?_ rfl
      funext b i
      by_cases hb : b = b₂
      · subst hb
        simp only [Function.update_self, hB', δ]
        cases hB b₁ i <;> cases hB b i <;> rfl
      · simp [Function.update, hb, hB']
  rw [card_product, card_univ, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hbij
  exact hbij

private theorem card_hash_collision_right {B C : Type*} [Fintype B] [Fintype C] [DecidableEq B]
    [DecidableEq C] (k : ℕ) {c₁ c₂ : C} (hne : c₁ ≠ c₂) :
    2 ^ k * (Finset.univ.filter fun r : (B → Fin k → Bool) × (C → Fin k → Bool) =>
        r.2 c₁ = r.2 c₂).card =
      Fintype.card ((B → Fin k → Bool) × (C → Fin k → Bool)) := by
  classical
  let e : ((B → Fin k → Bool) × (C → Fin k → Bool)) ≃
      ((C → Fin k → Bool) × (B → Fin k → Bool)) := Equiv.prodComm _ _
  have h := card_hash_collision_left (B := C) (C := B) k hne
  have hcard : (Finset.univ.filter fun r : (B → Fin k → Bool) × (C → Fin k → Bool) =>
      r.2 c₁ = r.2 c₂).card =
      (Finset.univ.filter fun r : (C → Fin k → Bool) × (B → Fin k → Bool) =>
        r.1 c₁ = r.1 c₂).card := by
    refine Finset.card_bij (fun r _ => e r) (fun r hr => ?_)
      (fun _ _ _ _ heq => e.injective heq) (fun r hr => ⟨e.symm r, ?_, e.apply_symm_apply r⟩)
    · rw [mem_filter] at hr ⊢; exact ⟨mem_univ _, hr.2⟩
    · rw [mem_filter] at hr ⊢; exact ⟨mem_univ _, hr.2⟩
  rw [hcard, h, Fintype.card_congr e]

/-- **Fact (`math.tex:95-100`)**: Every injection problem `(I, P)` admits a public-coin randomized
protocol of depth at most `2 k` with worst-case error at most `2^(-k)` (regardless of the promise
`P`). In particular, `k = 2` gives depth `≤ 4` and error `≤ 1 / 4`. -/
theorem exists_publicCoin_solves_of_isInjectionProblem {A B C : Type*}
    [Finite A] [Finite B] [Finite C] {T : PromiseProblem A B C}
    (hinj : IsInjectionProblem T) (k : ℕ) :
    ∃ μ : PublicCoinBlackboard A B C,
      μ.DepthLe (2 * k) ∧ μ.Solves ((1 / 2 : ℝ) ^ k) T := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have := Fintype.ofFinite C
  let H := (B → Fin k → Bool) × (C → Fin k → Bool)
  have : Nonempty H := ⟨(fun _ _ => false, fun _ _ => false)⟩
  let proto (r : H) : BlackboardProtocol A B C :=
    BlackboardProtocol.sendBitsA k
      (fun a => if h : ∃ y z, (a, y, z) ∈ T.accept then r.1 h.choose else fun _ => false)
      fun mB =>
        BlackboardProtocol.sendBitsA k
          (fun a => if h : ∃ y z, (a, y, z) ∈ T.accept then r.2 h.choose_spec.choose
            else fun _ => false)
          fun mC =>
            BlackboardProtocol.leaf
              (fun a => decide (∃ y z, (a, y, z) ∈ T.accept))
              (fun b => decide (r.1 b = mB))
              (fun c => decide (r.2 c = mC))
  let μ : PublicCoinBlackboard A B C := (Cslib.Probability.PMF.uniformOfFintype H).map proto
  have hdepth : ∀ r : H, (proto r).depth ≤ 2 * k := fun r => by
    have h1 : (proto r).depth ≤ k + k :=
      BlackboardProtocol.depth_sendBitsA_le (d := k) fun _ =>
        (BlackboardProtocol.depth_sendBitsA_le (d := 0) fun _ => le_rfl).trans (by omega)
    omega
  refine ⟨μ, ?_, ?_⟩
  · intro p hp
    rw [PMF.mem_support_map_iff] at hp
    obtain ⟨r, -, rfl⟩ := hp
    exact hdepth r
  · rintro ⟨a, b, c⟩ _
    have hacc (r : H) : (proto r).accepts (a, b, c) = true ↔
        ∃ h : ∃ y z, (a, y, z) ∈ T.accept, r.1 b = r.1 h.choose ∧
          r.2 c = r.2 h.choose_spec.choose := by
      simp only [proto, BlackboardProtocol.accepts_sendBitsA, BlackboardProtocol.accepts_leaf,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨h, hb⟩, hc⟩
        simp only [h, dite_true] at hb hc
        exact ⟨h, hb, hc⟩
      · rintro ⟨h, hb, hc⟩
        simp [h, hb, hc]
    have hpre_bound (bad : Finset H)
        (hsub : {r : H | (proto r).accepts (a, b, c) ≠ decide ((a, b, c) ∈ T.accept)} ⊆
          (bad : Set H)) :
        μ.errorProb T (a, b, c) ≤ (bad.card : ℝ) / Fintype.card H :=
      PublicCoinBlackboard.errorProb_map_uniform_le proto T (a, b, c) bad hsub
    by_cases hmem : (a, b, c) ∈ T.accept
    · refine (hpre_bound ∅ fun r hr => ?_).trans (by simp)
      exfalso
      apply hr
      rw [decide_eq_true hmem, hacc r]
      have hex : ∃ y z, (a, y, z) ∈ T.accept := ⟨b, c, hmem⟩
      have huniq : (a, hex.choose, hex.choose_spec.choose) = (a, b, c) :=
        hinj.1 _ hex.choose_spec.choose_spec _ hmem rfl
      simp only [Prod.mk.injEq] at huniq
      exact ⟨hex, congrArg r.1 huniq.2.1.symm, congrArg r.2 huniq.2.2.symm⟩
    · by_cases hex : ∃ y z, (a, y, z) ∈ T.accept
      · let y₁ := hex.choose
        let z₁ := hex.choose_spec.choose
        have hyz : (a, y₁, z₁) ∈ T.accept := hex.choose_spec.choose_spec
        have hne_pair : y₁ ≠ b ∨ z₁ ≠ c := by
          by_contra hboth
          push Not at hboth
          exact hmem (hboth.1 ▸ hboth.2 ▸ hyz)
        have hcard_pos : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos (α := H)
        rcases hne_pair with hy_ne | hz_ne
        · let bad := Finset.univ.filter fun r : H => r.1 y₁ = r.1 b
          refine (hpre_bound bad fun r hr => ?_).trans ?_
          · simp only [Set.mem_ofPred_eq, decide_eq_false hmem, ne_eq, Bool.not_eq_false] at hr
            obtain ⟨hex', hb, -⟩ := (hacc r).mp hr
            have heq_y : hex'.choose = y₁ :=
              congrArg (fun t => t.2.1) (hinj.1 _ hex'.choose_spec.choose_spec _ hyz rfl)
            exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (heq_y ▸ hb).symm⟩)
          · have hc : (2 : ℝ) ^ k * bad.card = Fintype.card H := by
              exact_mod_cast card_hash_collision_left (B := B) (C := C) k hy_ne
            rw [div_le_iff₀ hcard_pos, one_div, inv_pow, ← hc]
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            rw [inv_mul_cancel_left₀ h2pos.ne']
        · let bad := Finset.univ.filter fun r : H => r.2 z₁ = r.2 c
          refine (hpre_bound bad fun r hr => ?_).trans ?_
          · simp only [Set.mem_ofPred_eq, decide_eq_false hmem, ne_eq, Bool.not_eq_false] at hr
            obtain ⟨hex', -, hc⟩ := (hacc r).mp hr
            have heq_z : hex'.choose_spec.choose = z₁ :=
              congrArg (fun t => t.2.2) (hinj.1 _ hex'.choose_spec.choose_spec _ hyz rfl)
            exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (heq_z ▸ hc).symm⟩)
          · have hc : (2 : ℝ) ^ k * bad.card = Fintype.card H := by
              exact_mod_cast card_hash_collision_right (B := B) (C := C) k hz_ne
            rw [div_le_iff₀ hcard_pos, one_div, inv_pow, ← hc]
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            rw [inv_mul_cancel_left₀ h2pos.ne']
      · refine (hpre_bound ∅ fun r hr => ?_).trans (by simp)
        exfalso
        simp only [Set.mem_ofPred_eq, decide_eq_false hmem, ne_eq, Bool.not_eq_false] at hr
        obtain ⟨hex', -, -⟩ := (hacc r).mp hr
        exact hex hex'

/-- Constant-cost public-coin randomized protocol corollary (`math.tex:95-100`): every injection
problem has a 4-bit public-coin protocol with worst-case error at most `1 / 4`. -/
theorem exists_const_publicCoin_solves_of_isInjectionProblem {A B C : Type*}
    [Finite A] [Finite B] [Finite C] {T : PromiseProblem A B C}
    (hinj : IsInjectionProblem T) :
    ∃ μ : PublicCoinBlackboard A B C, μ.DepthLe 4 ∧ μ.Solves (1 / 4 : ℝ) T := by
  obtain ⟨μ, hd, hs⟩ := exists_publicCoin_solves_of_isInjectionProblem hinj 2
  refine ⟨μ, hd, fun t ht => (hs t ht).trans (by norm_num)⟩

end PublicCoinInjection

/-! ### Communication Complexity Equals `⌈log₂ χ(I, P)⌉` (`thm:coloring-is-communication`) -/

section ColoringIsCommunication

variable {A B C : Type*}

/-- Upper bound half of `thm:coloring-is-communication`: whenever the first projection `π₁` is
injective on `T.accept`, `CC(T) ≤ ⌈log₂ χ(T)⌉`. -/
theorem commComplexity_le_clog_chromaticNum {T : PromiseProblem A B C}
    (hinj₁ : ∀ x ∈ T.accept, ∀ y ∈ T.accept, x.1 = y.1 → x = y) :
    commComplexity T ≤ Nat.clog 2 (chromaticNum T) := by
  classical
  by_cases hempty : T.accept = ∅
  · let p : BlackboardProtocol A B C :=
      BlackboardProtocol.leaf (fun _ => false) (fun _ => false) (fun _ => false)
    have hp : p.Solves T := fun t _ => by simp [p, BlackboardProtocol.accepts_leaf, hempty]
    exact (commComplexity_le_of_solves hp).trans (Nat.zero_le _)
  · let k := chromaticNum T
    obtain ⟨τ, hτ⟩ := chromaticNum_spec T
    let d := Nat.clog 2 k
    let msgA : A → Fin d → Bool := fun a =>
      if h : ∃ y z, (a, y, z) ∈ T.accept then
        BlackboardProtocol.encodeFin k (τ ⟨(a, h.choose, h.choose_spec.choose),
          h.choose_spec.choose_spec⟩)
      else fun _ => false
    let p : BlackboardProtocol A B C :=
      BlackboardProtocol.sendBitsA d msgA fun m =>
        BlackboardProtocol.leaf
          (fun a => decide (∃ y z, (a, y, z) ∈ T.accept))
          (fun b => decide (∃ x z, ∃ h : (x, b, z) ∈ T.accept,
            BlackboardProtocol.encodeFin k (τ ⟨(x, b, z), h⟩) = m))
          (fun c => decide (∃ x y, ∃ h : (x, y, c) ∈ T.accept,
            BlackboardProtocol.encodeFin k (τ ⟨(x, y, c), h⟩) = m))
    have hp : p.Solves T := by
      rintro ⟨a, b, c⟩ htP
      simp only [p, BlackboardProtocol.accepts_sendBitsA, BlackboardProtocol.accepts_leaf,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨h1, ⟨x₂, z₂, h2, hm2⟩⟩, ⟨x₃, y₃, h3, hm3⟩⟩
        let u : {t // t ∈ T.accept} :=
          ⟨(a, h1.choose, h1.choose_spec.choose), h1.choose_spec.choose_spec⟩
        let col := τ u
        have hmA : msgA a = BlackboardProtocol.encodeFin k col := by simp [msgA, h1, u, col]
        have hcol2 : τ ⟨(x₂, b, z₂), h2⟩ = col :=
          BlackboardProtocol.encodeFin_injective k (hm2.trans hmA)
        have hcol3 : τ ⟨(x₃, y₃, c), h3⟩ = col :=
          BlackboardProtocol.encodeFin_injective k (hm3.trans hmA)
        exact ((hτ col).2 (a, b, c) htP ⟨u, rfl, rfl⟩ ⟨⟨(x₂, b, z₂), h2⟩, hcol2, rfl⟩
          ⟨⟨(x₃, y₃, c), h3⟩, hcol3, rfl⟩).1
      · intro hmem
        have h1 : ∃ y z, (a, y, z) ∈ T.accept := ⟨b, c, hmem⟩
        have hu : (a, h1.choose, h1.choose_spec.choose) = (a, b, c) :=
          hinj₁ _ h1.choose_spec.choose_spec _ hmem rfl
        have hmA : msgA a = BlackboardProtocol.encodeFin k (τ ⟨(a, b, c), hmem⟩) := by
          simp only [msgA, h1, dite_true]
          congr 2
          exact Subtype.ext hu
        exact ⟨⟨h1, ⟨a, c, hmem, hmA.symm⟩⟩, ⟨a, b, hmem, hmA.symm⟩⟩
    exact (commComplexity_le_of_solves hp).trans
      ((BlackboardProtocol.depth_sendBitsA_le (d := 0) fun _ => le_rfl).trans
        (by dsimp only [d, k]; omega))

/-- Lower bound half of `thm:coloring-is-communication`: any protocol solving an injection problem
`T` induces a proper coloring of `T` with at most `2 ^ p.depth` colors, hence
`χ(T) ≤ 2 ^ CC(T)` and `⌈log₂ χ(T)⌉ ≤ CC(T)`. -/
theorem chromaticNum_le_two_pow_commComplexity [Finite A] [Finite B] {T : PromiseProblem A B C}
    (hinj : IsInjectionProblem T) :
    chromaticNum T ≤ 2 ^ commComplexity T := by
  obtain ⟨p, hp, hd⟩ := exists_protocol_depth_le_commComplexity T
  have hcol : IsProperColoring T (fun x : {t // t ∈ T.accept} => p.leafIdx x.1) := by
    intro l
    refine ⟨fun x y _ _ hcoord => Subtype.ext ?_, fun t htP ⟨u, hu, hu1⟩ ⟨v, hv, hv2⟩
      ⟨w, hw, hw3⟩ => ?_⟩
    · rcases hcoord with h1 | h2 | h3
      · exact hinj.1 x.1 x.2 y.1 y.2 h1
      · exact hinj.2.1 x.1 x.2 y.1 y.2 h2
      · exact hinj.2.2 x.1 x.2 y.1 y.2 h3
    · have hu_cube := (p.mem_leafAcceptSet_iff l u.1).mpr
        ⟨hu, (hp u.1 (T.accept_subset u.2)).mpr u.2⟩
      have hv_cube := (p.mem_leafAcceptSet_iff l v.1).mpr
        ⟨hv, (hp v.1 (T.accept_subset v.2)).mpr v.2⟩
      have hw_cube := (p.mem_leafAcceptSet_iff l w.1).mpr
        ⟨hw, (hp w.1 (T.accept_subset w.2)).mpr w.2⟩
      have ht_cube : t.1 ∈ (p.leafAcceptSet l).1 ∧ t.2.1 ∈ (p.leafAcceptSet l).2.1 ∧
          t.2.2 ∈ (p.leafAcceptSet l).2.2 :=
        ⟨hu1 ▸ hu_cube.1, hv2 ▸ hv_cube.2.1, hw3 ▸ hw_cube.2.2⟩
      obtain ⟨ht_idx, ht_acc⟩ := (p.mem_leafAcceptSet_iff l t).mp ht_cube
      exact ⟨(hp t htP).mp ht_acc, ht_idx⟩
  exact (chromaticNum_le_of_isProperColoring hcol).trans
    (p.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right Nat.two_pos hd))

/-- **Theorem (`thm:coloring-is-communication`, `math.tex:123-133`)**: The deterministic
communication complexity of any promise injection problem `(I, P)` equals `⌈log₂ χ(I, P)⌉`. -/
theorem commComplexity_eq_clog_chromaticNum [Finite A] [Finite B] {T : PromiseProblem A B C}
    (hinj : IsInjectionProblem T) :
    commComplexity T = Nat.clog 2 (chromaticNum T) := by
  apply le_antisymm
  · exact commComplexity_le_clog_chromaticNum hinj.1
  · exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (chromaticNum_le_two_pow_commComplexity hinj)

/-- **Proposition (`fct:qzo-lb`, `math.tex:426-432`)**: If an NOF permutation problem `I` over
`Fin N` has communication complexity at most `k`, then `N² ≤ 2^k · Q_zo(⟨N, N, N⟩)`. -/
theorem sq_le_two_pow_mul_zeroOutSubrank_mm {N k : ℕ} {I : Finset (Fin N × Fin N × Fin N)}
    (hI : IsNOFPermutationProblem I) (hcc : commComplexity (nofLift I) ≤ k) :
    N ^ 2 ≤ 2 ^ k * zeroOutSubrank (mmPromise N) := by
  have hperm : IsPermutationProblem (nofLift I) :=
    (isNOFPermutationProblem_iff_isPermutationProblem_nofLift I).mp hI
  have hchi : chromaticNum (nofLift I) ≤ 2 ^ k :=
    (chromaticNum_le_two_pow_commComplexity hperm.1).trans (Nat.pow_le_pow_right Nat.two_pos hcc)
  have hcard : (nofLift I).accept.card = N ^ 2 := by
    rw [hperm.2, Fintype.card_prod, Fintype.card_fin, sq]
  calc N ^ 2 = (nofLift I).accept.card := hcard.symm
    _ ≤ chromaticNum (nofLift I) * indepNum (nofLift I) :=
        card_accept_le_chromaticNum_mul_indepNum (nofLift I)
    _ ≤ 2 ^ k * zeroOutSubrank (mmPromise N) :=
        Nat.mul_le_mul hchi (by
          simpa [nofLift_promise, nofPromise_fin] using indepNum_le_zeroOutSubrank (nofLift I))

/-- Real-valued form of `fct:qzo-lb` (`math.tex:428`): `Q_zo(⟨N, N, N⟩) ≥ N² · 2^(-k)`. -/
theorem zeroOutSubrank_mm_ge_of_commComplexity_le {N k : ℕ}
    {I : Finset (Fin N × Fin N × Fin N)} (hI : IsNOFPermutationProblem I)
    (hcc : commComplexity (nofLift I) ≤ k) :
    (N : ℝ) ^ 2 * (2 : ℝ) ^ (-(k : ℤ)) ≤ zeroOutSubrank (mmPromise N) := by
  have h : (N : ℝ) ^ 2 ≤ (2 : ℝ) ^ k * zeroOutSubrank (mmPromise N) := by
    exact_mod_cast sq_le_two_pow_mul_zeroOutSubrank_mm hI hcc
  rw [zpow_neg, zpow_natCast, mul_inv_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
  linarith

end ColoringIsCommunication

/-! ### Communication Hypergraph (`def:communication-hypergraph`, `math.tex:148-168`) -/

section CommunicationHypergraph

variable {α : Type*} [Fintype α]

/-- Projection equivalence `π₁₂ : I ≃ α × α` for an NOF permutation problem `I`. -/
noncomputable def nofProj12 {I : Finset (α × α × α)} (hI : IsNOFPermutationProblem I) :
    {t // t ∈ I} ≃ α × α where
  toFun t := (t.1.1, t.1.2.1)
  invFun p := ⟨(p.1, p.2, (hI.1 p.1 p.2).choose), (hI.1 p.1 p.2).choose_spec.1⟩
  left_inv := fun ⟨⟨x, y, _z⟩, ht⟩ =>
    Subtype.ext (Prod.ext rfl (Prod.ext rfl ((hI.1 x y).unique (hI.1 x y).choose_spec.1 ht)))
  right_inv := fun ⟨_, _⟩ => rfl

/-- Projection equivalence `π₂₃ : I ≃ α × α` for an NOF permutation problem `I`. -/
noncomputable def nofProj23 {I : Finset (α × α × α)} (hI : IsNOFPermutationProblem I) :
    {t // t ∈ I} ≃ α × α where
  toFun t := (t.1.2.1, t.1.2.2)
  invFun p := ⟨((hI.2.1 p.1 p.2).choose, p.1, p.2), (hI.2.1 p.1 p.2).choose_spec.1⟩
  left_inv := fun ⟨⟨_x, y, z⟩, ht⟩ =>
    Subtype.ext (Prod.ext ((hI.2.1 y z).unique (hI.2.1 y z).choose_spec.1 ht) rfl)
  right_inv := fun ⟨_, _⟩ => rfl

/-- Projection equivalence `π₃₁ : I ≃ α × α` sending `(x, y, z) ↦ (z, x)`. -/
noncomputable def nofProj31 {I : Finset (α × α × α)} (hI : IsNOFPermutationProblem I) :
    {t // t ∈ I} ≃ α × α where
  toFun t := (t.1.2.2, t.1.1)
  invFun p := ⟨(p.2, (hI.2.2 p.1 p.2).choose, p.1), (hI.2.2 p.1 p.2).choose_spec.1⟩
  left_inv := fun ⟨⟨x, _y, z⟩, ht⟩ =>
    Subtype.ext (Prod.ext rfl (Prod.ext ((hI.2.2 z x).unique (hI.2.2 z x).choose_spec.1 ht) rfl))
  right_inv := fun ⟨_, _⟩ => rfl

/-- The directed 3-hyperedges of the CFL83 communication hypergraph `H(I)`
(`def:communication-hypergraph`, `math.tex:148-153`): triples `(T₁, T₂, T₃) ∈ I³` corresponding to
`(x, y, z) ∈ α³` via `π₁₂(T₁) = (x, y)`, `π₂₃(T₂) = (y, z)`, `π₃₁(T₃) = (z, x)`. -/
noncomputable def commHypergraphEdges (I : Finset (α × α × α)) (hI : IsNOFPermutationProblem I) :
    Finset ({t // t ∈ I} × {t // t ∈ I} × {t // t ∈ I}) :=
  (Finset.univ : Finset (α × α × α)).map
    ⟨fun t => ((nofProj12 hI).symm (t.1, t.2.1), (nofProj23 hI).symm (t.2.1, t.2.2),
        (nofProj31 hI).symm (t.2.2, t.1)), by
      rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h
      simp only [Prod.mk.injEq] at h
      have h1 := (nofProj12 hI).symm.injective h.1
      have h2 := (nofProj23 hI).symm.injective h.2.1
      simp only [Prod.mk.injEq] at h1 h2
      exact Prod.ext h1.1 (Prod.ext h1.2 h2.2)⟩

/-- The colored communication hypergraph problem `(Δ(I), E(H(I)))` whose green terms are the
diagonal self-loops `{(t, t, t) | t ∈ I}`. -/
noncomputable def commHypergraphProblem (I : Finset (α × α × α)) (hI : IsNOFPermutationProblem I) :
    PromiseProblem {t // t ∈ I} {t // t ∈ I} {t // t ∈ I} where
  accept := I.attach.map ⟨fun t => (t, t, t), fun _ _ h => (Prod.mk.injEq .. ▸ h).1⟩
  promise := commHypergraphEdges I hI
  accept_subset := by
    intro e he
    rw [Finset.mem_map] at he
    obtain ⟨⟨⟨x, y, z⟩, ht⟩, -, rfl⟩ := he
    rw [commHypergraphEdges, Finset.mem_map]
    refine ⟨(x, y, z), mem_univ _, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · exact (nofProj12 hI).symm_apply_apply ⟨(x, y, z), ht⟩
    · exact (nofProj23 hI).symm_apply_apply ⟨(x, y, z), ht⟩
    · exact (nofProj31 hI).symm_apply_apply ⟨(x, y, z), ht⟩

/-- **Fact (`math.tex:155-165`)**: Reindexing the colored communication hypergraph `(Δ(I), E(H(I)))`
by `(π₁₂, π₂₃, π₃₁)` yields exactly `(Ĩ, P_NOF)`, mapping the diagonal `{(t, t, t) : t ∈ I}` onto
`Ĩ` and the adjacency hyperedges onto `P_NOF` (i.e., `⟨|α|, |α|, |α|⟩`). -/
theorem commHypergraphProblem_reindex_eq_nofLift (I : Finset (α × α × α))
    (hI : IsNOFPermutationProblem I) :
    (commHypergraphProblem I hI).reindex (nofProj12 hI) (nofProj23 hI) (nofProj31 hI) =
      nofLift I := by
  ext ⟨a, b, c⟩
  · rw [PromiseProblem.mem_reindex_accept, mem_nofLift_accept]
    simp only [commHypergraphProblem, Finset.mem_map, mem_attach, true_and]
    constructor
    · rintro ⟨⟨⟨x, y, z⟩, ht⟩, hEq⟩
      have h1 := congrArg (fun t => nofProj12 hI t.1) hEq
      have h2 := congrArg (fun t => nofProj23 hI t.2.1) hEq
      have h3 := congrArg (fun t => nofProj31 hI t.2.2) hEq
      simp only [nofProj12, nofProj23, nofProj31, Equiv.coe_fn_mk,
        Equiv.apply_symm_apply] at h1 h2 h3
      rcases h1 with rfl; rcases h2 with rfl; rcases h3 with rfl
      exact ⟨rfl, rfl, rfl, ht⟩
    · rintro ⟨h1, h2, h3, ht⟩
      refine ⟨⟨(a.1, a.2, b.2), ht⟩, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · apply (nofProj12 hI).injective
        rw [(nofProj12 hI).apply_symm_apply]
        rfl
      · apply (nofProj23 hI).injective
        rw [(nofProj23 hI).apply_symm_apply]
        exact Prod.ext h1 rfl
      · apply (nofProj31 hI).injective
        rw [(nofProj31 hI).apply_symm_apply]
        exact Prod.ext h2 h3.symm
  · rw [PromiseProblem.mem_reindex_promise, nofLift_promise, mem_nofPromise]
    simp only [commHypergraphProblem, commHypergraphEdges, Finset.mem_map, mem_univ, true_and,
      Prod.exists]
    constructor
    · rintro ⟨x, y, z, hEq⟩
      have h1 : (x, y) = a := by
        simpa using congrArg (fun t => nofProj12 hI t.1) hEq
      have h2 : (y, z) = b := by
        simpa using congrArg (fun t => nofProj23 hI t.2.1) hEq
      have h3 : (z, x) = c := by
        simpa using congrArg (fun t => nofProj31 hI t.2.2) hEq
      rcases h1 with rfl; rcases h2 with rfl; rcases h3 with rfl
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨a.1, a.2, b.2, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · rfl
      · exact congrArg (nofProj23 hI).symm (Prod.ext h1 rfl)
      · exact congrArg (nofProj31 hI).symm (Prod.ext h2 h3.symm)

/-- Tensor form of the communication-hypergraph Fact (`math.tex:155-160`): over `Fin N`, the
adjacency tensor of `H(I)` is a coordinate reindexing of `mmTensor K N N N` (and hence of
`Cslib.Tensor.mm N N N`). -/
theorem commHypergraph_adjTensor_eq_reindex_mm (K : Type*) [Zero K] [One K] {N : ℕ}
    (I : Finset (Fin N × Fin N × Fin N)) (hI : IsNOFPermutationProblem I) :
    Tensor.reindex (nofProj12 hI) (nofProj23 hI) (nofProj31 hI)
      ((commHypergraphProblem I hI).commTensor K) = mmTensor K N N N := by
  classical
  have hprom := congrArg PromiseProblem.promise (commHypergraphProblem_reindex_eq_nofLift I hI)
  funext a b c
  simp only [Tensor.reindex_apply, PromiseProblem.commTensor_apply_eq_ite, mmTensor_apply_eq_ite]
  refine if_congr ?_ rfl rfl
  have := congrArg (fun S => (a, b, c) ∈ S) hprom
  simpa [PromiseProblem.mem_reindex_promise, nofLift_promise, nofPromise_fin,
    mem_mmPromise] using this

end CommunicationHypergraph

/-! ### Strassen's Zeroing-Out Subrank Lower Bound (`[S87]`, `math.tex:199-206`) -/

section StrassenSubrank

/-- **Theorem (`[S87]`, `math.tex:199-206`)**: For every `N ≥ 1`, the zeroing-out subrank of the
matrix multiplication tensor `⟨N, N, N⟩` satisfies
`Q_zo(⟨N, N, N⟩) ≥ (N² / 9) exp(-4 √(log N))`. -/
theorem strassen_zeroOutSubrank_mm_lb (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) ^ 2 / 9 * Real.exp (-4 * Real.sqrt (Real.log N)) ≤
      zeroOutSubrank (mmPromise N) := by
  classical
  let M : ℕ := (N + 2) / 3
  have hM_ge : 1 ≤ M := by omega
  have h3M : 3 * M ≤ N + 2 := Nat.mul_div_le (N + 2) 3
  have hM_le_N : M ≤ N := by omega
  obtain ⟨A, hAsub, hAcard, hAfree⟩ := rothNumberNat_spec M
  have hAlts : ∀ a ∈ A, a < M := fun a ha => mem_range.mp (hAsub ha)
  let mkTriple (p : ℕ × ℕ) (hp : p ∈ Finset.range M ×ˢ A) :
      (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) :=
    let x := p.1
    let a := p.2
    have hx : x < M := mem_range.mp (mem_product.mp hp).1
    have ha : a < M := hAlts a (mem_product.mp hp).2
    ((⟨x, by omega⟩, ⟨x + a, by omega⟩),
     (⟨x + a, by omega⟩, ⟨x + 2 * a, by omega⟩),
     (⟨x + 2 * a, by omega⟩, ⟨x, by omega⟩))
  let S : Finset ((Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N)) :=
    (Finset.range M ×ˢ A).attach.image fun q => mkTriple q.1 q.2
  have hmk_inj : ∀ q₁ q₂ : {p // p ∈ Finset.range M ×ˢ A},
      mkTriple q₁.1 q₁.2 = mkTriple q₂.1 q₂.2 → q₁ = q₂ := by
    rintro ⟨⟨x₁, a₁⟩, h₁⟩ ⟨⟨x₂, a₂⟩, h₂⟩ hEq
    have hx : x₁ = x₂ := by simpa [mkTriple] using congrArg (fun t => t.1.1.val) hEq
    have hxa : x₁ + a₁ = x₂ + a₂ := by simpa [mkTriple] using congrArg (fun t => t.1.2.val) hEq
    have ha : a₁ = a₂ := by omega
    exact Subtype.ext (Prod.ext hx ha)
  have hScard : S.card = M * rothNumberNat M := by
    rw [Finset.card_image_of_injective _ hmk_inj, card_attach, card_product, card_range, hAcard]
  have hSind : IsIndependentSet (PromiseProblem.ofPromise (mmPromise N)) S := by
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro t ht
      rw [mem_image] at ht
      obtain ⟨q, -, rfl⟩ := ht
      simp [mkTriple, mem_mmPromise]
    · intro t₁ ht₁ t₂ ht₂ h1
      rw [mem_image] at ht₁ ht₂
      obtain ⟨⟨⟨x₁, a₁⟩, h₁⟩, -, rfl⟩ := ht₁
      obtain ⟨⟨⟨x₂, a₂⟩, h₂⟩, -, rfl⟩ := ht₂
      have hx : x₁ = x₂ := congrArg (fun p => p.1.val) h1
      have hxa : x₁ + a₁ = x₂ + a₂ := congrArg (fun p => p.2.val) h1
      have ha : a₁ = a₂ := by omega
      have hq : (⟨(x₁, a₁), h₁⟩ : {p // p ∈ Finset.range M ×ˢ A}) = ⟨(x₂, a₂), h₂⟩ :=
        Subtype.ext (Prod.ext hx ha)
      rw [hq]
    · intro t₁ ht₁ t₂ ht₂ h2
      rw [mem_image] at ht₁ ht₂
      obtain ⟨⟨⟨x₁, a₁⟩, h₁⟩, -, rfl⟩ := ht₁
      obtain ⟨⟨⟨x₂, a₂⟩, h₂⟩, -, rfl⟩ := ht₂
      have hxa : x₁ + a₁ = x₂ + a₂ := congrArg (fun p => p.1.val) h2
      have hx2a : x₁ + 2 * a₁ = x₂ + 2 * a₂ := congrArg (fun p => p.2.val) h2
      have ha : a₁ = a₂ := by omega
      have hx : x₁ = x₂ := by omega
      have hq : (⟨(x₁, a₁), h₁⟩ : {p // p ∈ Finset.range M ×ˢ A}) = ⟨(x₂, a₂), h₂⟩ :=
        Subtype.ext (Prod.ext hx ha)
      rw [hq]
    · intro t₁ ht₁ t₂ ht₂ h3
      rw [mem_image] at ht₁ ht₂
      obtain ⟨⟨⟨x₁, a₁⟩, h₁⟩, -, rfl⟩ := ht₁
      obtain ⟨⟨⟨x₂, a₂⟩, h₂⟩, -, rfl⟩ := ht₂
      have hx2a : x₁ + 2 * a₁ = x₂ + 2 * a₂ := congrArg (fun p => p.1.val) h3
      have hx : x₁ = x₂ := congrArg (fun p => p.2.val) h3
      have ha : a₁ = a₂ := by omega
      have hq : (⟨(x₁, a₁), h₁⟩ : {p // p ∈ Finset.range M ×ˢ A}) = ⟨(x₂, a₂), h₂⟩ :=
        Subtype.ext (Prod.ext hx ha)
      rw [hq]
    · rintro ⟨⟨i, j⟩, ⟨j', k⟩, ⟨k', i'⟩⟩ htP ⟨u, hu, hu1⟩ ⟨v, hv, hv2⟩ ⟨w, hw, hw3⟩
      simp only [PromiseProblem.ofPromise_promise, mem_mmPromise] at htP
      rcases htP with ⟨rfl, rfl, rfl⟩
      rw [mem_image] at hu hv hw
      obtain ⟨⟨⟨x₁, a₁⟩, h₁⟩, -, rfl⟩ := hu
      obtain ⟨⟨⟨x₂, a₂⟩, h₂⟩, -, rfl⟩ := hv
      obtain ⟨⟨⟨x₃, a₃⟩, h₃⟩, -, rfl⟩ := hw
      have hi1 : x₁ = i'.val := congrArg (fun p => p.1.val) hu1
      have hj1 : x₁ + a₁ = j.val := congrArg (fun p => p.2.val) hu1
      have hj2 : x₂ + a₂ = j.val := congrArg (fun p => p.1.val) hv2
      have hk2 : x₂ + 2 * a₂ = k.val := congrArg (fun p => p.2.val) hv2
      have hk3 : x₃ + 2 * a₃ = k.val := congrArg (fun p => p.1.val) hw3
      have hi3 : x₃ = i'.val := congrArg (fun p => p.2.val) hw3
      have hap : a₁ + a₂ = a₃ + a₃ := by omega
      have ha₁ : a₁ ∈ (A : Set ℕ) := mem_coe.mpr (mem_product.mp h₁).2
      have ha₂ : a₂ ∈ (A : Set ℕ) := mem_coe.mpr (mem_product.mp h₂).2
      have ha₃ : a₃ ∈ (A : Set ℕ) := mem_coe.mpr (mem_product.mp h₃).2
      have ha13 : a₁ = a₃ := hAfree ha₁ ha₃ ha₂ hap
      have ha23 : a₂ = a₃ := by omega
      refine mem_image.mpr ⟨⟨(x₁, a₁), h₁⟩, mem_attach _ _, ?_⟩
      simp only [mkTriple, Prod.mk.injEq, Fin.ext_iff]
      refine ⟨⟨hi1, hj1⟩, ⟨hj1, ?_⟩, ⟨?_, hi1⟩⟩ <;> omega
  have hQ : (M : ℝ) * (rothNumberNat M : ℝ) ≤ zeroOutSubrank (mmPromise N) := by
    exact_mod_cast (hScard ▸ card_le_indepNum hSind)
  have hbeh : (M : ℝ) * Real.exp (-4 * Real.sqrt (Real.log M)) ≤ rothNumberNat M :=
    Behrend.roth_lower_bound
  have hM_real : (N : ℝ) / 3 ≤ M := by
    have : N ≤ 3 * M := by omega
    have h' : (N : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast this
    linarith
  have hlog : Real.log M ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast hM_ge) (by exact_mod_cast hM_le_N)
  have hexp : Real.exp (-4 * Real.sqrt (Real.log N)) ≤ Real.exp (-4 * Real.sqrt (Real.log M)) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_le_sqrt hlog])
  have hMsq : (N : ℝ) ^ 2 / 9 ≤ (M : ℝ) ^ 2 := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  calc (N : ℝ) ^ 2 / 9 * Real.exp (-4 * Real.sqrt (Real.log N))
      ≤ (M : ℝ) ^ 2 * Real.exp (-4 * Real.sqrt (Real.log M)) :=
        mul_le_mul hMsq hexp (Real.exp_pos _).le (sq_nonneg _)
    _ = (M : ℝ) * ((M : ℝ) * Real.exp (-4 * Real.sqrt (Real.log M))) := by ring
    _ ≤ (M : ℝ) * (rothNumberNat M : ℝ) :=
        mul_le_mul_of_nonneg_left hbeh (Nat.cast_nonneg _)
    _ ≤ zeroOutSubrank (mmPromise N) := hQ

/-- Helper: for any `c > 0` and `ε > 0`, `exp (c * √(log N)) = o(N ^ ε)` as `N → ∞`. -/
theorem eventually_exp_sqrt_log_le_rpow {c ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Real.exp (c * Real.sqrt (Real.log N)) ≤ (N : ℝ) ^ ε := by
  have hlim : Tendsto (fun x : ℝ => Real.sqrt x / x) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hx.le, eq_div_iff hx.ne']
    have hx1 : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add hx]; norm_num
    calc (x ^ (1 / 2 : ℝ))⁻¹ * x
        = (x ^ (1 / 2 : ℝ))⁻¹ * (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by rw [hx1]
      _ = x ^ (1 / 2 : ℝ) := by
          rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hx _).ne', one_mul]
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hcomp := hlim.comp hlog
  have hmul : Tendsto (fun N : ℕ => c * (Real.sqrt (Real.log N) / Real.log N)) atTop (𝓝 0) := by
    simpa using hcomp.const_mul c
  filter_upwards [hmul.eventually (gt_mem_nhds hε), eventually_ge_atTop 2] with N hlt hN2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [Real.rpow_def_of_pos hNpos]
  apply Real.exp_le_exp.mpr
  have h1 : c * Real.sqrt (Real.log N) / Real.log N ≤ ε := by
    rw [mul_div_assoc]; exact hlt.le
  exact (div_le_iff₀ hlogpos).mp h1 |>.trans_eq (mul_comm ε _)

/-- Asymptotic form of Strassen's theorem (`[S87]`, `math.tex:200-205`): for every `ε > 0`,
eventually `N^(2 - ε) ≤ Q_zo(⟨N, N, N⟩)`. -/
theorem strassen_zeroOutSubrank_mm_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 - ε) ≤ zeroOutSubrank (mmPromise N) := by
  have h1 := eventually_exp_sqrt_log_le_rpow (c := 4) (ε := ε / 2) (by linarith)
  have h2 : ∀ᶠ N : ℕ in atTop, (9 : ℝ) ≤ (N : ℝ) ^ (ε / 2) :=
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 2)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (9 : ℝ))
  filter_upwards [h1, h2, eventually_ge_atTop 1] with N hexp h9 hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hprod : 9 * Real.exp (4 * Real.sqrt (Real.log N)) ≤ (N : ℝ) ^ ε := by
    calc 9 * Real.exp (4 * Real.sqrt (Real.log N))
        ≤ (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) :=
          mul_le_mul h9 hexp (Real.exp_pos _).le (by positivity)
      _ = (N : ℝ) ^ ε := by rw [← Real.rpow_add hNpos]; ring_nf
  have hlb := strassen_zeroOutSubrank_mm_lb N hN1
  refine le_trans ?_ hlb
  have hrew : (N : ℝ) ^ (2 - ε) = (N : ℝ) ^ 2 / (N : ℝ) ^ ε := by
    rw [Real.rpow_sub hNpos, Real.rpow_two]
  rw [hrew, div_mul_eq_mul_div, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

/-- **Fact (`fct:mat-mult-product`, `math.tex:242-248`)**: The Kronecker product of two cyclic
matrix multiplication tensors `⟨p₁, q₁, r₁⟩ ⊗ ⟨p₂, q₂, r₂⟩` equals `⟨p₁ p₂, q₁ q₂, r₁ r₂⟩` up to
the canonical coordinate reindexing `(Fin a × Fin b) × (Fin c × Fin d) ≃ Fin (a c) × Fin (b d)`. -/
def mmProdEquiv (a₁ b₁ a₂ b₂ : ℕ) :
    (Fin a₁ × Fin b₁) × (Fin a₂ × Fin b₂) ≃ Fin (a₁ * a₂) × Fin (b₁ * b₂) :=
  (Equiv.prodProdProdComm (Fin a₁) (Fin b₁) (Fin a₂) (Fin b₂)).trans
    (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)

theorem kronecker_mmSet_reindex (p₁ q₁ r₁ p₂ q₂ r₂ : ℕ) :
    ((PromiseProblem.ofPromise (mmSet p₁ q₁ r₁)).kronecker
      (PromiseProblem.ofPromise (mmSet p₂ q₂ r₂))).reindex
      (mmProdEquiv p₁ q₁ p₂ q₂) (mmProdEquiv q₁ r₁ q₂ r₂) (mmProdEquiv r₁ p₁ r₂ p₂) =
      PromiseProblem.ofPromise (mmSet (p₁ * p₂) (q₁ * q₂) (r₁ * r₂)) := by
  have hset : ∀ (a : Fin (p₁ * p₂) × Fin (q₁ * q₂)) (b : Fin (q₁ * q₂) × Fin (r₁ * r₂))
      (c : Fin (r₁ * r₂) × Fin (p₁ * p₂)),
      ((a, b, c) ∈ (((PromiseProblem.ofPromise (mmSet p₁ q₁ r₁)).kronecker
        (PromiseProblem.ofPromise (mmSet p₂ q₂ r₂))).reindex
        (mmProdEquiv p₁ q₁ p₂ q₂) (mmProdEquiv q₁ r₁ q₂ r₂) (mmProdEquiv r₁ p₁ r₂ p₂)).promise ↔
        (a, b, c) ∈ mmSet (p₁ * p₂) (q₁ * q₂) (r₁ * r₂)) := by
    intro a b c
    rw [PromiseProblem.mem_reindex_promise, PromiseProblem.kronecker_promise,
      PromiseProblem.mem_kroneckerFinset, PromiseProblem.ofPromise_promise,
      PromiseProblem.ofPromise_promise, mem_mmSet, mem_mmSet, mem_mmSet]
    simp only [mmProdEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
      Equiv.prodProdProdComm_symm, Equiv.prodCongr_apply, Equiv.prodProdProdComm_apply]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
      exact ⟨finProdFinEquiv.symm.injective (Prod.ext h1 h4),
        finProdFinEquiv.symm.injective (Prod.ext h2 h5),
        finProdFinEquiv.symm.injective (Prod.ext h3 h6)⟩
    · rintro ⟨h1, h2, h3⟩
      simp [h1, h2, h3]
  ext ⟨a, b, c⟩
  · rw [PromiseProblem.mem_reindex_accept, PromiseProblem.kronecker_accept,
      PromiseProblem.ofPromise_accept, PromiseProblem.ofPromise_accept,
      PromiseProblem.ofPromise_accept]
    have := hset a b c
    rwa [PromiseProblem.mem_reindex_promise, PromiseProblem.kronecker_promise,
      PromiseProblem.ofPromise_promise, PromiseProblem.ofPromise_promise] at this
  · simpa [PromiseProblem.ofPromise_promise] using hset a b c

/-- The `k`-th Kronecker power of `mmPromise N` equals `mmPromise (N ^ k)` up to reindexing. -/
theorem kroneckerPow_mmPromise_reindex (N k : ℕ) :
    ∃ (eA eB eC : (Fin k → Fin N × Fin N) ≃ Fin (N ^ k) × Fin (N ^ k)),
      ((PromiseProblem.ofPromise (mmPromise N)).kroneckerPow k).reindex eA eB eC =
        PromiseProblem.ofPromise (mmPromise (N ^ k)) := by
  let e : (Fin k → Fin N × Fin N) ≃ Fin (N ^ k) × Fin (N ^ k) :=
    (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin N) (fun _ => Fin N)).trans
      (Equiv.prodCongr finFunctionFinEquiv finFunctionFinEquiv)
  refine ⟨e, e, e, ?_⟩
  have hmem : ∀ (a b c : Fin (N ^ k) × Fin (N ^ k)),
      (a, b, c) ∈
          (((PromiseProblem.ofPromise (mmPromise N)).kroneckerPow k).reindex e e e).promise ↔
        (a, b, c) ∈ mmPromise (N ^ k) := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
    rw [PromiseProblem.mem_reindex_promise, PromiseProblem.kroneckerPow_promise,
      PromiseProblem.mem_kroneckerPowFinset, PromiseProblem.ofPromise_promise]
    simp only [mem_mmPromise, e, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.arrowProdEquivProdArrow_symm_apply]
    simp only [forall_and, ← funext_iff, EmbeddingLike.apply_eq_iff_eq]
  ext ⟨a, b, c⟩
  · rw [PromiseProblem.mem_reindex_accept, PromiseProblem.kroneckerPow_accept,
      PromiseProblem.ofPromise_accept, PromiseProblem.ofPromise_accept]
    have := hmem a b c
    rwa [PromiseProblem.mem_reindex_promise, PromiseProblem.kroneckerPow_promise,
      PromiseProblem.ofPromise_promise] at this
  · simpa [PromiseProblem.ofPromise_promise] using hmem a b c

/-- **Corollary (`math.tex:166-168`)**: For any NOF permutation problem `I` over a finite alphabet
`α` with `1 ≤ |α|`, the adjacency tensor of its communication hypergraph `H(I)` has maximal
asymptotic zeroing-out subrank `|I| = |α|²`:
`lim_{k → ∞} Q_zo(H(I)^{⊗ k})^(1/k) = |α|²`. -/
theorem tendsto_asympZeroOutSubrank_commHypergraph {α : Type*} [Fintype α]
    (I : Finset (α × α × α)) (hI : IsNOFPermutationProblem I) (hne : Nonempty α) :
    Tendsto
      (fun k : ℕ =>
        ((zeroOutSubrank (((PromiseProblem.ofPromise (commHypergraphEdges I hI)).kroneckerPow
          k).promise) : ℝ)) ^ (1 / (k : ℝ)))
      atTop (𝓝 ((Fintype.card α : ℝ) ^ 2)) := by
  let N := Fintype.card α
  have hN1 : 1 ≤ N := Fintype.card_pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hq_eq : ∀ k : ℕ,
      zeroOutSubrank (((PromiseProblem.ofPromise (commHypergraphEdges I hI)).kroneckerPow
        k).promise) = zeroOutSubrank (mmPromise (N ^ k)) := by
    intro k
    let eα : α ≃ Fin N := Fintype.equivFin α
    let e1 : {t // t ∈ I} ≃ Fin N × Fin N := (nofProj12 hI).trans (Equiv.prodCongr eα eα)
    let e2 : {t // t ∈ I} ≃ Fin N × Fin N := (nofProj23 hI).trans (Equiv.prodCongr eα eα)
    let e3 : {t // t ∈ I} ≃ Fin N × Fin N := (nofProj31 hI).trans (Equiv.prodCongr eα eα)
    have hstep1 : (PromiseProblem.ofPromise (commHypergraphEdges I hI)).reindex e1 e2 e3 =
        PromiseProblem.ofPromise (mmPromise N) := by
      have hprom := congrArg PromiseProblem.promise
        (commHypergraphProblem_reindex_eq_nofLift I hI)
      have hsub : ∀ a b c, (a, b, c) ∈
          ((PromiseProblem.ofPromise (commHypergraphEdges I hI)).reindex e1 e2 e3).promise ↔
          (a, b, c) ∈ mmPromise N := by
        rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
        rw [PromiseProblem.mem_reindex_promise, PromiseProblem.ofPromise_promise]
        have h' := congrArg (fun S => ((eα.symm a₁, eα.symm a₂), (eα.symm b₁, eα.symm b₂),
            (eα.symm c₁, eα.symm c₂)) ∈ S) hprom
        simp only [PromiseProblem.mem_reindex_promise, commHypergraphProblem, nofLift_promise,
          mem_nofPromise] at h'
        simp only [e1, e2, e3, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
          Equiv.prodCongr_apply, Prod.map_apply, h', mem_mmPromise,
          EmbeddingLike.apply_eq_iff_eq]
      ext ⟨a, b, c⟩
      · rw [PromiseProblem.mem_reindex_accept, PromiseProblem.ofPromise_accept,
          PromiseProblem.ofPromise_accept]
        have := hsub a b c
        rwa [PromiseProblem.mem_reindex_promise, PromiseProblem.ofPromise_promise] at this
      · simpa [PromiseProblem.ofPromise_promise] using hsub a b c
    let e1k := Equiv.arrowCongr (Equiv.refl (Fin k)) e1
    let e2k := Equiv.arrowCongr (Equiv.refl (Fin k)) e2
    let e3k := Equiv.arrowCongr (Equiv.refl (Fin k)) e3
    have hpow1 :
        ((PromiseProblem.ofPromise (commHypergraphEdges I hI)).kroneckerPow k).reindex
          e1k e2k e3k = (PromiseProblem.ofPromise (mmPromise N)).kroneckerPow k := by
      have hbase : ∀ (a b c : Fin N × Fin N),
          (e1.symm a, e2.symm b, e3.symm c) ∈ commHypergraphEdges I hI ↔
            (a, b, c) ∈ mmPromise N := fun a b c => by
        have := congrArg (fun T => (a, b, c) ∈ T.promise) hstep1
        simpa [PromiseProblem.mem_reindex_promise] using this
      ext ⟨a, b, c⟩
      · simp only [PromiseProblem.mem_reindex_accept, PromiseProblem.kroneckerPow_accept,
          PromiseProblem.mem_kroneckerPowFinset, PromiseProblem.ofPromise_accept, e1k, e2k, e3k,
          Equiv.arrowCongr_symm, Equiv.refl_symm, Equiv.arrowCongr_apply, Equiv.coe_refl,
          Function.comp_apply, id_eq, hbase]
      · simp only [PromiseProblem.mem_reindex_promise, PromiseProblem.kroneckerPow_promise,
          PromiseProblem.mem_kroneckerPowFinset, PromiseProblem.ofPromise_promise, e1k, e2k, e3k,
          Equiv.arrowCongr_symm, Equiv.refl_symm, Equiv.arrowCongr_apply, Equiv.coe_refl,
          Function.comp_apply, id_eq, hbase]
    obtain ⟨fA, fB, fC, hpow2⟩ := kroneckerPow_mmPromise_reindex N k
    have hacc_eq :
        ((PromiseProblem.ofPromise (commHypergraphEdges I hI)).kroneckerPow k).accept =
        ((PromiseProblem.ofPromise (commHypergraphEdges I hI)).kroneckerPow k).promise := by
      simp
    rw [zeroOutSubrank_eq_indepNum_of_accept_eq_promise hacc_eq,
      ← indepNum_reindex e1k e2k e3k, hpow1, ← indepNum_reindex fA fB fC, hpow2,
      ← zeroOutSubrank_eq_indepNum_of_accept_eq_promise (T := PromiseProblem.ofPromise
        (mmPromise (N ^ k))) rfl, PromiseProblem.ofPromise_promise]
  have hupper : ∀ k : ℕ, 1 ≤ k →
      ((zeroOutSubrank (mmPromise (N ^ k)) : ℝ)) ^ (1 / (k : ℝ)) ≤ (N : ℝ) ^ 2 := by
    intro k hk
    have hle : zeroOutSubrank (mmPromise (N ^ k)) ≤ (N ^ k) ^ 2 := by
      obtain ⟨S, hS, hcard⟩ := exists_isIndependentSet_card_eq_zeroOutSubrank (mmPromise (N ^ k))
      have hinj : (S : Set ((Fin (N ^ k) × Fin (N ^ k)) × (Fin (N ^ k) × Fin (N ^ k)) ×
          (Fin (N ^ k) × Fin (N ^ k)))).InjOn Prod.fst :=
        fun x hx y hy h => hS.2.1.1 x hx y hy h
      have hle' : S.card ≤ Fintype.card (Fin (N ^ k) × Fin (N ^ k)) := by
        simpa [Finset.card_image_of_injOn hinj] using Finset.card_le_univ (S.image Prod.fst)
      simpa [hcard, Fintype.card_prod, Fintype.card_fin, sq] using hle'
    have hleR : (zeroOutSubrank (mmPromise (N ^ k)) : ℝ) ≤ ((N : ℝ) ^ 2) ^ k := by
      have : ((N ^ k) ^ 2 : ℝ) = ((N : ℝ) ^ 2) ^ k := by ring
      exact (Nat.cast_le.mpr hle).trans_eq (by simpa using this)
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    calc ((zeroOutSubrank (mmPromise (N ^ k)) : ℝ)) ^ (1 / (k : ℝ))
        ≤ (((N : ℝ) ^ 2) ^ k) ^ (1 / (k : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hleR (by positivity)
      _ = (N : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg _),
            mul_one_div_cancel hkpos.ne', Real.rpow_one]
  have hlower : ∀ k : ℕ, 1 ≤ k →
      (N : ℝ) ^ 2 * ((1 / 9 : ℝ) ^ (1 / (k : ℝ)) *
        Real.exp (-4 * Real.sqrt (Real.log (N : ℝ)) / Real.sqrt (k : ℝ))) ≤
      ((zeroOutSubrank (mmPromise (N ^ k)) : ℝ)) ^ (1 / (k : ℝ)) := by
    intro k hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hlb := strassen_zeroOutSubrank_mm_lb (N ^ k) (Nat.one_le_pow k N hN1)
    have hlog_pow : Real.log ((N ^ k : ℕ) : ℝ) = k * Real.log N := by
      rw [Nat.cast_pow, Real.log_pow]
    have hsqrt_pow : Real.sqrt (Real.log ((N ^ k : ℕ) : ℝ)) =
        Real.sqrt k * Real.sqrt (Real.log N) := by
      rw [hlog_pow, Real.sqrt_mul hkpos.le]
    have hexp_eq : (Real.exp (-4 * Real.sqrt (Real.log ((N ^ k : ℕ) : ℝ)))) ^ (1 / (k : ℝ)) =
        Real.exp (-4 * Real.sqrt (Real.log N) / Real.sqrt k) := by
      rw [← Real.exp_mul, hsqrt_pow]
      congr 1
      have hsq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hkpos.le
      have hsq_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hkpos).ne'
      rw [mul_one_div, eq_div_iff hsq_ne, div_mul_eq_mul_div, div_eq_iff hkpos.ne']
      calc -4 * (Real.sqrt k * Real.sqrt (Real.log N)) * Real.sqrt k
          = -4 * Real.sqrt (Real.log N) * (Real.sqrt k * Real.sqrt k) := by ring
        _ = -4 * Real.sqrt (Real.log N) * k := by rw [hsq]
    have hbase_eq : (((((N ^ k : ℕ) : ℝ) ^ 2 / 9) *
        Real.exp (-4 * Real.sqrt (Real.log ((N ^ k : ℕ) : ℝ)))) ^ (1 / (k : ℝ))) =
        (N : ℝ) ^ 2 * ((1 / 9 : ℝ) ^ (1 / (k : ℝ)) *
          Real.exp (-4 * Real.sqrt (Real.log N) / Real.sqrt k)) := by
      rw [div_eq_mul_one_div, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.mul_rpow (by positivity) (by positivity), hexp_eq, Nat.cast_pow,
        show ((N : ℝ) ^ k) ^ 2 = ((N : ℝ) ^ 2) ^ k by ring,
        ← Real.rpow_natCast ((N : ℝ) ^ 2) k, ← Real.rpow_mul (sq_nonneg _),
        mul_one_div_cancel hkpos.ne', Real.rpow_one, mul_assoc]
    rw [← hbase_eq]
    exact Real.rpow_le_rpow (by positivity) hlb (by positivity)
  have h1 : Tendsto (fun k : ℕ => (1 / 9 : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have hc : Tendsto (fun x : ℝ => (1 / 9 : ℝ) ^ x) (𝓝 0) (𝓝 1) := by
      simpa [Real.rpow_zero] using
        (Real.continuousAt_const_rpow (b := (0 : ℝ)) (show (1 / 9 : ℝ) ≠ 0 by norm_num)).tendsto
    exact hc.comp h0
  have h2 : Tendsto (fun k : ℕ => Real.exp (-4 * Real.sqrt (Real.log N) / Real.sqrt k))
      atTop (𝓝 1) := by
    have hsq : Tendsto (fun k : ℕ => Real.sqrt (k : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hdiv : Tendsto (fun k : ℕ => -4 * Real.sqrt (Real.log N) / Real.sqrt (k : ℝ))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsq
    have he : Tendsto Real.exp (𝓝 0) (𝓝 1) := by
      simpa [Real.exp_zero] using Real.continuous_exp.tendsto 0
    exact he.comp hdiv
  have hlow_lim : Tendsto
      (fun k : ℕ => (N : ℝ) ^ 2 * ((1 / 9 : ℝ) ^ (1 / (k : ℝ)) *
        Real.exp (-4 * Real.sqrt (Real.log N) / Real.sqrt k)))
      atTop (𝓝 ((N : ℝ) ^ 2)) := by
    simpa using (h1.mul h2).const_mul ((N : ℝ) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    rw [hq_eq k]; exact hlower k hk
  · filter_upwards [eventually_ge_atTop 1] with k hk
    rw [hq_eq k]; exact hupper k hk

end StrassenSubrank

/-! ### Automorphism Group and Symmetry Covering (`lem:coloring-from-symmetry`) -/

section SymmetryCovering

variable {A B C : Type*}

/-- An automorphism `σ = (σ₁, σ₂, σ₃)` of a colored tensor `T = (I, P)` (`math.tex:209-211`). -/
@[ext]
structure TensorAut (T : PromiseProblem A B C) where
  /-- Permutation of the first coordinate. -/
  σ₁ : Equiv.Perm A
  /-- Permutation of the second coordinate. -/
  σ₂ : Equiv.Perm B
  /-- Permutation of the third coordinate. -/
  σ₃ : Equiv.Perm C
  /-- Preserves the accepting set `T.accept`. -/
  map_accept : ∀ t, (σ₁ t.1, σ₂ t.2.1, σ₃ t.2.2) ∈ T.accept ↔ t ∈ T.accept
  /-- Preserves the promise set `T.promise`. -/
  map_promise : ∀ t, (σ₁ t.1, σ₂ t.2.1, σ₃ t.2.2) ∈ T.promise ↔ t ∈ T.promise

namespace TensorAut

/-- Coordinatewise action of a tensor automorphism on `A × B × C`. -/
@[expose] def act {T : PromiseProblem A B C} (σ : TensorAut T) (t : A × B × C) : A × B × C :=
  (σ.σ₁ t.1, σ.σ₂ t.2.1, σ.σ₃ t.2.2)

/-- Action of a tensor automorphism on an explicit triple `(a, b, c)`. -/
theorem act_mk {T : PromiseProblem A B C} (σ : TensorAut T) (a : A) (b : B) (c : C) :
    σ.act (a, b, c) = (σ.σ₁ a, σ.σ₂ b, σ.σ₃ c) := rfl

/-- Coordinatewise action as an equivalence `A × B × C ≃ A × B × C`. -/
def toEquiv {T : PromiseProblem A B C} (σ : TensorAut T) : (A × B × C) ≃ (A × B × C) :=
  Equiv.prodCongr σ.σ₁ (Equiv.prodCongr σ.σ₂ σ.σ₃)

/-- Identity automorphism. -/
def id (T : PromiseProblem A B C) : TensorAut T where
  σ₁ := 1
  σ₂ := 1
  σ₃ := 1
  map_accept _ := Iff.rfl
  map_promise _ := Iff.rfl

/-- Composition of automorphisms. -/
def comp {T : PromiseProblem A B C} (σ τ : TensorAut T) : TensorAut T where
  σ₁ := σ.σ₁ * τ.σ₁
  σ₂ := σ.σ₂ * τ.σ₂
  σ₃ := σ.σ₃ * τ.σ₃
  map_accept t := (σ.map_accept (τ.act t)).trans (τ.map_accept t)
  map_promise t := (σ.map_promise (τ.act t)).trans (τ.map_promise t)

/-- Inverse automorphism. -/
def inv {T : PromiseProblem A B C} (σ : TensorAut T) : TensorAut T where
  σ₁ := σ.σ₁⁻¹
  σ₂ := σ.σ₂⁻¹
  σ₃ := σ.σ₃⁻¹
  map_accept t := by
    have h := σ.map_accept (σ.σ₁⁻¹ t.1, σ.σ₂⁻¹ t.2.1, σ.σ₃⁻¹ t.2.2)
    simpa using h.symm
  map_promise t := by
    have h := σ.map_promise (σ.σ₁⁻¹ t.1, σ.σ₂⁻¹ t.2.1, σ.σ₃⁻¹ t.2.2)
    simpa using h.symm

theorem act_comp {T : PromiseProblem A B C} (σ τ : TensorAut T) (t : A × B × C) :
    (σ.comp τ).act t = σ.act (τ.act t) := by rfl

theorem act_inv_act {T : PromiseProblem A B C} (σ : TensorAut T) (t : A × B × C) :
    σ.inv.act (σ.act t) = t := by
  simp [act, inv]

theorem act_act_inv {T : PromiseProblem A B C} (σ : TensorAut T) (t : A × B × C) :
    σ.act (σ.inv.act t) = t := by
  simp [act, inv]

/-- Left multiplication by `τ` is a bijection on `TensorAut T`. -/
def mulLeftEquiv {T : PromiseProblem A B C} (τ : TensorAut T) :
    TensorAut T ≃ TensorAut T where
  toFun σ := τ.comp σ
  invFun σ := τ.inv.comp σ
  left_inv σ := by ext x <;> simp [comp, inv]
  right_inv σ := by ext x <;> simp [comp, inv]

/-- Automorphisms map independent sets to independent sets. -/
theorem map_isIndependentSet {T : PromiseProblem A B C} (σ : TensorAut T)
    {S : Finset (A × B × C)} (hS : IsIndependentSet T S) :
    IsIndependentSet T (S.map σ.toEquiv.toEmbedding) := by
  have hre : T.reindex σ.σ₁ σ.σ₂ σ.σ₃ = T := by
    ext ⟨a, b, c⟩
    · rw [PromiseProblem.mem_reindex_accept]
      exact σ.inv.map_accept (a, b, c)
    · rw [PromiseProblem.mem_reindex_promise]
      exact σ.inv.map_promise (a, b, c)
  have h := (isIndependentSet_reindex_iff σ.σ₁ σ.σ₂ σ.σ₃ T S).mpr hS
  rwa [hre] at h

/-- `TensorAut T` is finite when `A, B, C` are finite. -/
noncomputable instance instFintype [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    [DecidableEq B] [DecidableEq C] {T : PromiseProblem A B C} : Fintype (TensorAut T) :=
  Fintype.ofInjective (fun σ : TensorAut T => (σ.σ₁, σ.σ₂, σ.σ₃)) fun σ τ h => by
    simp only [Prod.mk.injEq] at h
    exact TensorAut.ext h.1 h.2.1 h.2.2

end TensorAut

/-- Trivial linear-gap bound: `χ(T) ≤ |I| - α(T) + 1`. -/
theorem chromaticNum_le_card_sub_indepNum_add_one (T : PromiseProblem A B C) :
    chromaticNum T ≤ T.accept.card - indepNum T + 1 := by
  classical
  obtain ⟨S, hS, hScard⟩ := exists_isIndependentSet_card_eq_indepNum T
  let R := T.accept \ S
  have hRcard : R.card = T.accept.card - indepNum T := by
    rw [Finset.card_sdiff_of_subset hS.1, hScard]
  let e : Fin R.card ≃ {t // t ∈ R} := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let f : Fin (R.card + 1) → Finset (A × B × C) := fun i =>
    if h : i.val < R.card then {(e ⟨i.val, h⟩).1} else S
  have hle := chromaticNum_le_of_cover f (fun i => by
    dsimp only [f]
    split_ifs with h
    · exact isIndependentSet_singleton (mem_sdiff.mp (e ⟨i.val, h⟩).2).1
    · exact hS) (fun t ht => by
    by_cases htS : t ∈ S
    · refine ⟨⟨R.card, Nat.lt_succ_self _⟩, ?_⟩
      simp [f, htS]
    · have htR : t ∈ R := mem_sdiff.mpr ⟨ht, htS⟩
      let j := e.symm ⟨t, htR⟩
      refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
      simp [f, j.isLt, j])
  exact hRcard ▸ hle

/-- **Lemma (`lem:coloring-from-symmetry`, sharp universal form, `math.tex:213-231`)**:
If `Aut(T)` acts transitively on the nonempty green set `T.accept`, then
`χ(T) ≤ (1 + ln |I|) · |I| / α(T)` (proved via `Cslib.exists_cover_card_le_of_const_hit`). -/
theorem chromaticNum_le_of_transitive [Finite A] [Finite B] [Finite C]
    {T : PromiseProblem A B C} (hne : T.accept.Nonempty)
    (htrans : ∀ a ∈ T.accept, ∀ b ∈ T.accept, ∃ σ : TensorAut T, σ.act a = b) :
    (chromaticNum T : ℝ) ≤
      (1 + Real.log T.accept.card) * T.accept.card / indepNum T := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have := Fintype.ofFinite C
  have : Nonempty (TensorAut T) := ⟨TensorAut.id T⟩
  obtain ⟨S, hS, hScard⟩ := exists_isIndependentSet_card_eq_indepNum T
  let hit : TensorAut T → A × B × C → Prop := fun σ t => t ∈ S.map σ.toEquiv.toEmbedding
  have hconst : ∀ a ∈ T.accept, ∀ b ∈ T.accept,
      (Finset.univ.filter (hit · a)).card = (Finset.univ.filter (hit · b)).card := by
    intro a ha b hb
    obtain ⟨τ, hτ⟩ := htrans a ha b hb
    refine Finset.card_bij (fun σ _ => τ.comp σ) (fun σ hσ => ?_)
      (fun _ _ _ _ h => (TensorAut.mulLeftEquiv τ).injective h) (fun σ hσ => ?_)
    · rw [mem_filter] at hσ ⊢
      refine ⟨mem_univ _, ?_⟩
      dsimp only [hit] at hσ ⊢
      rw [Finset.mem_map] at hσ ⊢
      obtain ⟨s, hsS, hsEq⟩ := hσ.2
      have hsAct : σ.act s = a := hsEq
      exact ⟨s, hsS, by change (τ.comp σ).act s = b; rw [TensorAut.act_comp, hsAct, hτ]⟩
    · rw [mem_filter] at hσ
      refine ⟨τ.inv.comp σ, mem_filter.mpr ⟨mem_univ _, ?_⟩,
        (TensorAut.mulLeftEquiv τ).apply_symm_apply σ⟩
      dsimp only [hit] at hσ ⊢
      rw [Finset.mem_map] at hσ ⊢
      obtain ⟨s, hsS, hsEq⟩ := hσ.2
      have hsAct : σ.act s = b := hsEq
      refine ⟨s, hsS, ?_⟩
      change (τ.inv.comp σ).act s = a
      rw [TensorAut.act_comp, hsAct, ← hτ, TensorAut.act_inv_act]
  have hsum : ∑ σ : TensorAut T, ((T.accept.filter (hit σ ·)).card : ℝ) =
      (Fintype.card (TensorAut T) : ℝ) * (indepNum T : ℝ) := by
    have heach (σ : TensorAut T) : (T.accept.filter (hit σ ·)).card = indepNum T := by
      have hsub : S.map σ.toEquiv.toEmbedding ⊆ T.accept := (σ.map_isIndependentSet hS).1
      have hEq : T.accept.filter (hit σ ·) = S.map σ.toEquiv.toEmbedding := by
        ext t; simp only [mem_filter, hit, and_iff_right_iff_imp]; exact fun h => hsub h
      rw [hEq, card_map, hScard]
    simp [heach, Finset.sum_const, nsmul_eq_mul]
  have hMpos : (0 : ℝ) < Fintype.card (TensorAut T) * indepNum T := by
    have h1 : (0 : ℝ) < Fintype.card (TensorAut T) := by exact_mod_cast Fintype.card_pos
    have h2 : (0 : ℝ) < indepNum T := by exact_mod_cast indepNum_pos_of_nonempty hne
    positivity
  obtain ⟨G, hGcov, hGcard⟩ :=
    Cslib.exists_cover_card_le_of_const_hit hne hit hconst hMpos hsum.ge
  let eG : Fin G.card ≃ {σ // σ ∈ G} := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  have hchi : chromaticNum T ≤ G.card :=
    chromaticNum_le_of_cover (fun i => S.map (eG i).1.toEquiv.toEmbedding)
      (fun i => (eG i).1.map_isIndependentSet hS)
      (fun t ht => by
        obtain ⟨σ, hσG, hhit⟩ := hGcov t ht
        refine ⟨eG.symm ⟨σ, hσG⟩, ?_⟩
        simpa [hit] using hhit)
  have hAutPos : (Fintype.card (TensorAut T) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Fintype.card_pos).ne'
  calc (chromaticNum T : ℝ) ≤ G.card := by exact_mod_cast hchi
    _ ≤ (1 + Real.log T.accept.card) * T.accept.card * Fintype.card (TensorAut T) /
        (Fintype.card (TensorAut T) * indepNum T) := hGcard
    _ = (1 + Real.log T.accept.card) * T.accept.card / indepNum T := by
        field_simp

/-- **Lemma (`lem:coloring-from-symmetry`, base-2 log form for `|I| ≥ 2`, `math.tex:213-231`)**:
Whenever `Aut(T)` acts transitively on `T.accept` and `2 ≤ |I|`, the literal base-2 bound
`χ(T) ≤ (|I| / α(T)) * log₂ |I|` holds. -/
theorem chromaticNum_le_logb_of_transitive [Finite A] [Finite B] [Finite C]
    {T : PromiseProblem A B C} (hcard : 2 ≤ T.accept.card)
    (htrans : ∀ a ∈ T.accept, ∀ b ∈ T.accept, ∃ σ : TensorAut T, σ.act a = b) :
    (chromaticNum T : ℝ) ≤ (T.accept.card : ℝ) / indepNum T * Real.logb 2 T.accept.card := by
  have hne : T.accept.Nonempty := Finset.card_pos.mp (by omega)
  have hαpos : (0 : ℝ) < indepNum T := by exact_mod_cast indepNum_pos_of_nonempty hne
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hbig : 10 ≤ T.accept.card
  · have h1 := chromaticNum_le_of_transitive hne htrans
    have hlog10 : (2.3 : ℝ) ≤ Real.log T.accept.card := by
      have h10 : (10 : ℝ) ≤ T.accept.card := by exact_mod_cast hbig
      have h8 : Real.exp (2.3 : ℝ) ≤ 10 := by
        have h23 : (2.3 : ℝ) = 2 + 0.3 := by norm_num
        -- Use `Real.log_two_gt_d9` and `2^3 = 8`, `exp 2.3 < 10`:
        -- `Real.log 10 ≥ Real.log (2^3 * (5/4))` or `Real.exp_bound`
        have hexp1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
        have hpow : Real.exp 2.3 ≤ Real.exp 1 ^ (23 / 10 : ℝ) := by
          rw [← Real.exp_one_rpow]; norm_num
        have h10' : (2.72 : ℝ) ^ (23 : ℕ) ≤ 10 ^ (10 : ℕ) := by norm_num
        have h272 : Real.exp 1 ≤ 2.72 := by linarith
        have hrpow : (Real.exp 1) ^ (23 : ℕ) ≤ (10 : ℝ) ^ (10 : ℕ) :=
          (pow_le_pow_left₀ (Real.exp_pos 1).le h272 23).trans h10'
        have hroot := Real.rpow_le_rpow (by positivity) hrpow (show (0 : ℝ) ≤ 1 / 10 by norm_num)
        have hl : ((Real.exp 1) ^ (23 : ℕ)) ^ (1 / 10 : ℝ) = Real.exp 2.3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.exp_pos 1).le,
            ← Real.exp_one_rpow]; norm_num
        have hr : ((10 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = 10 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      exact (Real.le_log_iff_exp_le (by positivity)).mpr (h8.trans h10)
    have h1plus : 1 + Real.log T.accept.card ≤ Real.logb 2 T.accept.card := by
      rw [Real.logb, le_div_iff₀ hlog2_pos]
      have hlt := Real.log_two_lt_d9
      nlinarith
    calc (chromaticNum T : ℝ)
        ≤ (1 + Real.log T.accept.card) * T.accept.card / indepNum T := h1
      _ = (T.accept.card : ℝ) / indepNum T * (1 + Real.log T.accept.card) := by ring
      _ ≤ (T.accept.card : ℝ) / indepNum T * Real.logb 2 T.accept.card :=
          mul_le_mul_of_nonneg_left h1plus (by positivity)
  · have hlin : (chromaticNum T : ℝ) ≤ T.accept.card - indepNum T + 1 := by
      have hαle : indepNum T ≤ T.accept.card := indepNum_le_card_accept T
      have hnat := chromaticNum_le_card_sub_indepNum_add_one T
      have hcast : (chromaticNum T : ℝ) ≤ ((T.accept.card - indepNum T + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_add, Nat.cast_sub hαle, Nat.cast_one] at hcast
      exact hcast
    refine hlin.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hαpos, Real.logb, mul_div_assoc',
      le_div_iff₀ hlog2_pos]
    have hαle : indepNum T ≤ T.accept.card := indepNum_le_card_accept T
    have hα1 : 1 ≤ indepNum T := indepNum_pos_of_nonempty hne
    have hlt2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hgt2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
    set m := T.accept.card
    set a := indepNum T
    have hm_le : m ≤ 9 := by omega
    have hquad : ((m : ℝ) - a + 1) * a ≤ ((m + 1 : ℝ) / 2) ^ 2 := by
      nlinarith [sq_nonneg ((m : ℝ) + 1 - 2 * a)]
    have h_m_log : ((m : ℝ) - a + 1) * a * Real.log 2 ≤ m * Real.log m := by
      have hlog3 : 1 ≤ Real.log 3 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        linarith [Real.exp_one_lt_d9]
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      have hlog5 : Real.log 4 ≤ Real.log 5 := Real.log_le_log (by norm_num) (by norm_num)
      have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      have hlog7 : Real.log 6 ≤ Real.log 7 := Real.log_le_log (by norm_num) (by norm_num)
      have hlog8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
      have hlog9 : Real.log 9 = 2 * Real.log 3 := by
        rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      interval_cases m
      · have h2 : ((2 : ℝ) - a + 1) * a ≤ 2 := by
          interval_cases a <;> norm_num
        push_cast; nlinarith
      · push_cast at hquad ⊢; nlinarith
      · push_cast at hquad ⊢; nlinarith
      · push_cast at hquad ⊢; nlinarith
      · push_cast at hquad ⊢; nlinarith
      · push_cast at hquad ⊢; nlinarith
      · push_cast at hquad ⊢; nlinarith
      · push_cast at hquad ⊢; nlinarith
    nlinarith

/-- **Counterexample to the literal `|I| = 1` case of `lem:coloring-from-symmetry`
(`math.tex:217`)**: the singleton tensor `T = ({(0,0,0)}, {(0,0,0)})` is automorphism-transitive
with `|I| = 1`, `α(T) = 1`, and `χ(T) = 1 > 0 = (|I| / α(T)) * log₂ |I|`. -/
theorem lem_coloring_from_symmetry_counterexample_card_one :
    let T : PromiseProblem (Fin 1) (Fin 1) (Fin 1) := PromiseProblem.ofPromise {(0, 0, 0)}
    (∀ a ∈ T.accept, ∀ b ∈ T.accept, ∃ σ : TensorAut T, σ.act a = b) ∧
    T.accept.card = 1 ∧
    (T.accept.card : ℝ) / indepNum T * Real.logb 2 T.accept.card < chromaticNum T := by
  intro T
  refine ⟨fun a ha b hb => ⟨TensorAut.id T, by
      simp only [T, PromiseProblem.ofPromise_accept, mem_singleton] at ha hb
      rw [ha, hb]; rfl⟩,
    by simp [T], ?_⟩
  have hchi : 0 < chromaticNum T := chromaticNum_pos_of_nonempty ⟨(0, 0, 0), by simp [T]⟩
  have hcast : (0 : ℝ) < chromaticNum T := by exact_mod_cast hchi
  simpa [T, Real.logb_one] using hcast

/-- The matrix multiplication tensor `⟨N, N, N⟩` is automorphism-transitive on its support. -/
theorem mmPromise_aut_transitive (N : ℕ) :
    ∀ a ∈ (PromiseProblem.ofPromise (mmPromise N)).accept,
      ∀ b ∈ (PromiseProblem.ofPromise (mmPromise N)).accept,
      ∃ σ : TensorAut (PromiseProblem.ofPromise (mmPromise N)), σ.act a = b := by
  rintro ⟨⟨i₁, j₁⟩, ⟨j₁', k₁⟩, ⟨k₁', i₁'⟩⟩ ha ⟨⟨i₂, j₂⟩, ⟨j₂', k₂⟩, ⟨k₂', i₂'⟩⟩ hb
  simp only [PromiseProblem.ofPromise_accept, mem_mmPromise] at ha hb
  rcases ha with ⟨rfl, rfl, rfl⟩
  rcases hb with ⟨rfl, rfl, rfl⟩
  let pi := Equiv.swap i₁' i₂'
  let pj := Equiv.swap j₁ j₂
  let pk := Equiv.swap k₁ k₂
  refine ⟨{
    σ₁ := Equiv.prodCongr pi pj
    σ₂ := Equiv.prodCongr pj pk
    σ₃ := Equiv.prodCongr pk pi
    map_accept := fun ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩ => by
      simp only [PromiseProblem.ofPromise_accept, mem_mmPromise, Equiv.prodCongr_apply,
        Prod.map_apply, EmbeddingLike.apply_eq_iff_eq]
    map_promise := fun ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, c₂⟩⟩ => by
      simp only [PromiseProblem.ofPromise_promise, mem_mmPromise, Equiv.prodCongr_apply,
        Prod.map_apply, EmbeddingLike.apply_eq_iff_eq]
  }, ?_⟩
  simp [TensorAut.act, pi, pj, pk]

/-- **Corollary (`cor:mat-mult-coloring`, explicit form, `math.tex:233-239`)**:
For every `N ≥ 1`, `χ(⟨N, N, N⟩) ≤ 9 (1 + 3 ln N) · N · exp(4 √(ln N))`. -/
theorem matMul_chromaticNum_le (N : ℕ) (hN : 1 ≤ N) :
    (chromaticNum (PromiseProblem.ofPromise (mmPromise N)) : ℝ) ≤
      9 * (1 + 3 * Real.log N) * N * Real.exp (4 * Real.sqrt (Real.log N)) := by
  have hne : (PromiseProblem.ofPromise (mmPromise N)).accept.Nonempty :=
    ⟨((⟨0, hN⟩, ⟨0, hN⟩), (⟨0, hN⟩, ⟨0, hN⟩), (⟨0, hN⟩, ⟨0, hN⟩)),
      by simp [mem_mmPromise]⟩
  have hsym := chromaticNum_le_of_transitive hne (mmPromise_aut_transitive N)
  have hcard : (PromiseProblem.ofPromise (mmPromise N)).accept.card = N ^ 3 := by
    simp [card_mmPromise]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : Real.log ((N ^ 3 : ℕ) : ℝ) = 3 * Real.log N := by
    rw [Nat.cast_pow, Real.log_pow]; norm_num
  have hlb := strassen_zeroOutSubrank_mm_lb N hN
  have hαpos : (0 : ℝ) < indepNum (PromiseProblem.ofPromise (mmPromise N)) := by
    exact_mod_cast indepNum_pos_of_nonempty hne
  have hnum_nonneg : 0 ≤ (1 + 3 * Real.log N) * (N : ℝ) ^ 3 := by
    have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    positivity
  calc (chromaticNum (PromiseProblem.ofPromise (mmPromise N)) : ℝ)
      ≤ (1 + 3 * Real.log N) * (N : ℝ) ^ 3 /
          indepNum (PromiseProblem.ofPromise (mmPromise N)) := by
        rw [hcard, hlog, Nat.cast_pow] at hsym
        exact hsym
    _ ≤ (1 + 3 * Real.log N) * (N : ℝ) ^ 3 /
          ((N : ℝ) ^ 2 / 9 * Real.exp (-4 * Real.sqrt (Real.log N))) :=
        div_le_div_of_nonneg_left hnum_nonneg (by positivity) hlb
    _ = 9 * (1 + 3 * Real.log N) * N * Real.exp (4 * Real.sqrt (Real.log N)) := by
        rw [neg_mul, Real.exp_neg]
        field_simp

/-- **Corollary (`cor:mat-mult-coloring`, asymptotic form, `math.tex:233-239`)**:
For every `ε > 0`, eventually `χ(⟨N, N, N⟩) ≤ N^(1 + ε)`. -/
theorem matMul_chromaticNum_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (chromaticNum (PromiseProblem.ofPromise (mmPromise N)) : ℝ) ≤ (N : ℝ) ^ (1 + ε) := by
  have h1 := eventually_exp_sqrt_log_le_rpow (c := 4) (ε := ε / 2) (by linarith)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ) ^ (ε / 2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by linarith : (0 : ℝ) < ε / 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have h2 : ∀ᶠ N : ℕ in atTop, 9 * (1 + 3 * Real.log N) ≤ (N : ℝ) ^ (ε / 2) := by
    have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (ε / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 2)).comp tendsto_natCast_atTop_atTop
    have hcomb : Tendsto (fun N : ℕ => (9 + 27 * Real.log N) / (N : ℝ) ^ (ε / 2)) atTop (𝓝 0) := by
      have ha : Tendsto (fun N : ℕ => (9 : ℝ) / (N : ℝ) ^ (ε / 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hpow
      have hb : Tendsto (fun N : ℕ => 27 * (Real.log (N : ℝ) / (N : ℝ) ^ (ε / 2)))
          atTop (𝓝 0) := by simpa using hlog.const_mul 27
      simpa [add_div, mul_div_assoc] using ha.add hb
    filter_upwards [hcomb.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with N hlt hN
    have hpos : (0 : ℝ) < (N : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
    have := (div_le_iff₀ hpos).mp hlt.le
    linarith
  filter_upwards [h1, h2, eventually_ge_atTop 1] with N hexp h9 hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  calc (chromaticNum (PromiseProblem.ofPromise (mmPromise N)) : ℝ)
      ≤ 9 * (1 + 3 * Real.log N) * N * Real.exp (4 * Real.sqrt (Real.log N)) :=
        matMul_chromaticNum_le N hN
    _ = N * (9 * (1 + 3 * Real.log N) * Real.exp (4 * Real.sqrt (Real.log N))) := by ring
    _ ≤ N * ((N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h9 hexp (Real.exp_pos _).le (by positivity)) hNpos.le
    _ = (N : ℝ) ^ (1 + ε) := by
        rw [← Real.rpow_add hNpos, show ε / 2 + ε / 2 = ε by ring,
          ← Real.rpow_one_add' hNpos.le (by linarith)]

end SymmetryCovering

end Papers.arxiv_2302_11476
