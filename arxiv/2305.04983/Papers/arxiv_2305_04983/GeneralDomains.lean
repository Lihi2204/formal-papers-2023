module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Srikanth Srinivasan,
   Madhu Sudan, "Low-Degree Testing Over Grids", arXiv:2305.04983,
   https://arxiv.org/abs/2305.04983. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2305_04983.LowDegreeTesting

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Product Grids, Fourier-Degree Testability, and Degree-Testing Impossibility
(`arXiv:2305.04983`, Section 5 & Sections 1.1–1.3)

This module formalizes Section 5 (*More general domains*) and the remaining headline theorems of
Prashanth Amireddy, Srikanth Srinivasan, and Madhu Sudan, *"Low-Degree Testing Over Grids"*
(`arXiv:2305.04983`), strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with concrete non-degenerate joint-hypothesis non-vacuity witnesses:

- **Theorem 1.1 (`theorem_1_1_symmetric_junta`, `theorem_1_1_gen_dom_junta`)**: non-adaptive
  one-sided local testability of junta-degree-$d$ functions over symmetric grids ($s^{O(s^2 d)}$
  queries) and arbitrary product grids $\mathcal{S}_1 \times \dots \times \mathcal{S}_n \to
  \mathcal{G}$ ($O_{s, d}(1)$ queries, $s = \max_i |\mathcal{S}_i|$).
- **Corollary 1.2 (`corollary_1_2_fourier_degree_testable`,
  `corollary_1_2_fourier_degree_complex`)**: local testability of real- and complex-valued
  Fourier-degree-$\le d$ functions on $\Omega^n$ in $s^{O(s^2 d)}$ queries ($s = |\Omega|$).
- **Theorem 1.5 (`theorem_1_5_impossible_quantitative`, `theorem_1_5_impossible`)**: for every
  $n \ge 1$, constructs a finite field $\mathbb{F}$ and subsets $\mathcal{S}_1, \dots,
  \mathcal{S}_n \subseteq \mathbb{F}$ of cardinality $3$ such that any (even adaptive) $q$-query
  local tester for degree-$1$ functions $\mathcal{S}_1 \times \dots \times \mathcal{S}_n \to
  \mathbb{F}$ satisfies $n \le 6 \cdot 3^q$ ($q = \Omega(\log n)$), ruling out $O(1)$-query local
  testability.
-/

public section

noncomputable section

open Finset Function PaperLib PaperLib.Coding PaperLib.QueryComplexity
open scoped BigOperators ENNReal

namespace Papers.arxiv_2305_04983

/-! ### 1. Theorem 1.1 & Corollary 1.2: Junta-Degree and Fourier-Degree Testing -/

/-- Explicit query-complexity bound `symJuntaQueryComplexity s d = s ^ O(s^2 d)` for symmetric
domains `|S_i| = s` (Theorem 1.1 second part & Corollary 1.2, `main.tex` L84, L110). -/
def symJuntaQueryComplexity (s d : ℕ) : ℕ :=
  if s < 2 then 1
  else ⌈1 / juntaTestRate s d⌉₊ * s ^ nobleK juntaPsi s d

/-- Least common multiple `L(s) = lcm {1, ..., s}` used to embed asymmetric grids with
`1 ≤ |S_i| ≤ s` into `ZMod L(s) ^ n` (`main.tex` L1127). -/
def lcmUpTo (s : ℕ) : ℕ :=
  (Finset.Icc 1 s).lcm id

/-- Explicit query-complexity bound `genJuntaQueryComplexity s d = O_{s, d}(1)` independent of `n`
for arbitrary product grids with `max_i |S_i| ≤ s` (Theorem 1.1 first part, `main.tex` L82). -/
def genJuntaQueryComplexity (s d : ℕ) : ℕ :=
  symJuntaQueryComplexity (lcmUpTo s) d

/-- **Theorem 1.1 (Symmetric Grids, `main.tex` L84 & L398)**: for any `s d n : ℕ`, any family
`S : Fin n → Type*` of finite nonempty domains with `∀ i, Fintype.card (S i) = s`, and any additive
abelian group `G`, `juntaDegFamily (Fin n) S G d` is non-adaptively (and adaptively) one-sided
locally testable in `symJuntaQueryComplexity s d = s ^ O(s^2 d)` queries. -/
theorem theorem_1_1_symmetric_junta {s d n : ℕ}
    (S : Fin n → Type*) [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (hcard : ∀ i : Fin n, Fintype.card (S i) = s)
    (G : Type*) [AddCommGroup G] [DecidableEq G] :
    IsNonAdaptiveQLocallyTestable (juntaDegFamily (Fin n) S G d)
      (symJuntaQueryComplexity s d) ∧
    IsQLocallyTestable (juntaDegFamily (Fin n) S G d)
      (symJuntaQueryComplexity s d) := by
  classical
  have hna : IsNonAdaptiveQLocallyTestable (juntaDegFamily (Fin n) S G d)
      (symJuntaQueryComplexity s d) := by
    by_cases hs2 : s < 2
    · unfold symJuntaQueryComplexity
      simp only [hs2, ↓reduceIte]
      have hsub_dom : Subsingleton (∀ i, S i) := by
        refine ⟨fun x y ↦ funext fun i ↦ ?_⟩
        have hle1 : Fintype.card (S i) ≤ 1 := by rw [hcard i]; omega
        exact @Subsingleton.elim (S i) (Fintype.card_le_one_iff_subsingleton.mp hle1) _ _
      have hall_junta : ∀ f : (∀ i, S i) → G, f ∈ juntaDegFamily (Fin n) S G d := by
        intro f
        exact HasJuntaDegreeLE.of_isJunta
          ⟨∅, Nat.zero_le d, fun x y _ ↦ congrArg f (@Subsingleton.elim _ hsub_dom x y)⟩
      refine ⟨⟨PMF.pure ⟨fun _ i ↦ Classical.arbitrary (S i), fun _ ↦ true⟩⟩,
        fun _ _ ↦ by simp,
        fun f hf ↦ False.elim (hf (hall_junta f))⟩
    · push Not at hs2
      unfold symJuntaQueryComplexity
      simp only [not_lt.mpr hs2, ↓reduceIte]
      have : NeZero s := ⟨by omega⟩
      let k := nobleK juntaPsi s d
      have hk : 1 ≤ k := by
        have := (nobleW_bounds (ψ := juntaPsi) (d := d) (by decide) hs2).1; omega
      let e_i : ∀ i : Fin n, ZMod s ≃ S i := fun i ↦
        Fintype.equivOfCardEq (by rw [ZMod.card, hcard i])
      let toGrid (z : Fin n → ZMod s) : ∀ i, S i := fun i ↦ e_i i (z i)
      let fromGrid (x : ∀ i, S i) : Fin n → ZMod s := fun i ↦ (e_i i).symm (x i)
      let m_rep := ⌈1 / juntaTestRate s d⌉₊
      let T₀ : LocalTester (∀ i, S i) G (s ^ min n k) :=
        ⟨(juntaDegTester s d k n hk G).dist.map (QueryRule.pullback toGrid)⟩
      let T_rep := T₀.repeatAll m_rep
      have hq_le : m_rep * s ^ min n k ≤ m_rep * s ^ k :=
        Nat.mul_le_mul_left m_rep (Nat.pow_le_pow_right (by omega) (Nat.min_le_right n k))
      have hdist_eq : ∀ f : (∀ i, S i) → G, juntaDegDist d (f ∘ toGrid) = juntaDegDist d f := by
        intro f
        have hham : ∀ g₁ g₂ : (∀ i, S i) → G,
            hammingDist (g₁ ∘ toGrid) (g₂ ∘ toGrid) = hammingDist g₁ g₂ := by
          intro g₁ g₂
          unfold hammingDist
          exact Finset.card_bij (fun z _ ↦ toGrid z)
            (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
            (fun _ _ _ _ h ↦ funext fun i ↦ (e_i i).injective (congrFun h i))
            (fun x hx ↦ ⟨fromGrid x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have htg : toGrid (fromGrid x) = x := funext fun i ↦ (e_i i).apply_symm_apply (x i)
              simpa [htg] using (Finset.mem_filter.mp hx).2⟩,
              funext fun i ↦ (e_i i).apply_symm_apply (x i)⟩)
        have hset : hammingDist (f ∘ toGrid) '' juntaDegFamily (Fin n) (fun _ ↦ ZMod s) G d =
            hammingDist f '' juntaDegFamily (Fin n) S G d := by
          ext m
          simp only [Set.mem_image]
          constructor
          · rintro ⟨Q, hQ, rfl⟩
            let Q' := Q ∘ fromGrid
            have hQ' : Q' ∈ juntaDegFamily (Fin n) S G d :=
              hQ.comp_subst (T := S) id (fun i a ↦ (e_i i).symm a)
            refine ⟨Q', hQ', ?_⟩
            have h1 : Q' ∘ toGrid = Q :=
              funext fun z ↦ congrArg Q (funext fun i ↦ (e_i i).symm_apply_apply (z i))
            rw [← hham f Q', h1]
          · rintro ⟨P, hP, rfl⟩
            let P' := P ∘ toGrid
            have hP' : P' ∈ juntaDegFamily (Fin n) (fun _ ↦ ZMod s) G d :=
              hP.comp_subst (T := fun _ ↦ ZMod s) id (fun i a ↦ e_i i a)
            exact ⟨P', hP', hham f P⟩
        have hcard_dom : Fintype.card (Fin n → ZMod s) = Fintype.card (∀ i, S i) := by
          rw [Fintype.card_fun, ZMod.card, Fintype.card_pi]
          simp_rw [hcard]; simp
        exact relDistToSet_congr hset hcard_dom
      have hT₀_acc : ∀ f : (∀ i, S i) → G,
          T₀.acceptProb f = (juntaDegTester s d k n hk G).acceptProb (f ∘ toGrid) := by
        intro f; dsimp [T₀]; rw [NonAdaptiveTester.acceptProb_map_rule]; rfl
      have hT₀_rej : ∀ f : (∀ i, S i) → G,
          T₀.rejectProb f = (juntaDegTester s d k n hk G).rejectProb (f ∘ toGrid) := by
        intro f
        rw [NonAdaptiveTester.rejectProb_eq_one_sub_acceptProb,
          NonAdaptiveTester.rejectProb_eq_one_sub_acceptProb, hT₀_acc f]
      refine ⟨T_rep.padQueries hq_le, fun f hf ↦ ?_, fun f _ ↦ ?_⟩
      · rw [NonAdaptiveTester.acceptProb_padQueries, NonAdaptiveTester.acceptProb_repeatAll,
          hT₀_acc f,
          (theorem_3_3_junta_deg_test hs2 (f ∘ toGrid)).1
            (hf.comp_subst (T := fun _ ↦ ZMod s) id (fun i a ↦ e_i i a)),
          one_pow]
      · rw [NonAdaptiveTester.rejectProb_padQueries]
        refine NonAdaptiveTester.rejectProb_repeatAll_ge_half T₀
          (juntaTestRate_pos hs2)
          (relDistToSet_nonneg f _)
          (relDistToSet_le_one f (juntaDegFamily_nonempty _ S G d))
          (Nat.le_ceil _) ?_
        rw [hT₀_rej f]
        change juntaTestRate s d * juntaDegDist d f ≤ _
        rw [← hdist_eq f]
        exact (theorem_3_3_junta_deg_test hs2 (f ∘ toGrid)).2
  exact ⟨hna, hna.toAdaptive⟩

/-- **Theorem 1.1 (`thm:gen-dom-junta`, General Product Grids, Section 1.1 L80–83 & Section 5.1
L1126–1158)**: for any `s d n : ℕ`, any family `S : Fin n → Type*` of finite nonempty domains with
`∀ i, Fintype.card (S i) ≤ s`, and any additive abelian group `G`, `juntaDegFamily (Fin n) S G d`
is non-adaptively (and adaptively) one-sided locally testable in
`genJuntaQueryComplexity s d = O_{s, d}(1)` queries (independent of `n`). -/
theorem theorem_1_1_gen_dom_junta {s d n : ℕ}
    (S : Fin n → Type*) [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (hcard : ∀ i : Fin n, Fintype.card (S i) ≤ s)
    (G : Type*) [AddCommGroup G] [DecidableEq G] :
    IsNonAdaptiveQLocallyTestable (juntaDegFamily (Fin n) S G d)
      (genJuntaQueryComplexity s d) ∧
    IsQLocallyTestable (juntaDegFamily (Fin n) S G d)
      (genJuntaQueryComplexity s d) := by
  classical
  have hna : IsNonAdaptiveQLocallyTestable (juntaDegFamily (Fin n) S G d)
      (genJuntaQueryComplexity s d) := by
    let L := lcmUpTo s
    by_cases hL2 : L < 2
    · -- Then `s < 2`, so every `Fintype.card (S i) = 1`!
      have hs_lt2 : s < 2 := by
        by_contra hs2
        push Not at hs2
        have h2_mem : 2 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨by omega, hs2⟩
        have h2_dvd : 2 ∣ L := Finset.dvd_lcm h2_mem
        have hL_ne0 : L ≠ 0 := by
          unfold L lcmUpTo
          intro hL0
          rw [Finset.lcm_eq_zero_iff] at hL0
          rcases hL0 with ⟨x, hx, hx0⟩
          dsimp only [id] at hx0
          have := (Finset.mem_Icc.mp hx).1
          omega
        have h2_le_L : 2 ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero hL_ne0) h2_dvd
        omega
      unfold genJuntaQueryComplexity symJuntaQueryComplexity
      simp only [show lcmUpTo s < 2 from hL2, ↓reduceIte]
      have hsub_dom : Subsingleton (∀ i, S i) := by
        refine ⟨fun x y ↦ funext fun i ↦ ?_⟩
        have hle1 : Fintype.card (S i) ≤ 1 := (hcard i).trans (by omega)
        exact @Subsingleton.elim (S i) (Fintype.card_le_one_iff_subsingleton.mp hle1) _ _
      have hall_junta : ∀ f : (∀ i, S i) → G, f ∈ juntaDegFamily (Fin n) S G d :=
        fun f ↦ HasJuntaDegreeLE.of_isJunta
          ⟨∅, Nat.zero_le d, fun x y _ ↦ congrArg f (@Subsingleton.elim _ hsub_dom x y)⟩
      refine ⟨⟨PMF.pure ⟨fun _ i ↦ Classical.arbitrary (S i), fun _ ↦ true⟩⟩,
        fun _ _ ↦ by simp,
        fun f hf ↦ False.elim (hf (hall_junta f))⟩
    · push Not at hL2
      have : NeZero L := ⟨by omega⟩
      -- Every `s_i = Fintype.card (S i)` satisfies `1 ≤ s_i ≤ s`, hence `s_i ∣ L`!
      let L_i (i : Fin n) : ℕ := L / Fintype.card (S i)
      have hmul_Li : ∀ i : Fin n, Fintype.card (S i) * L_i i = L := by
        intro i
        have hpos_i : 1 ≤ Fintype.card (S i) := Fintype.card_pos
        have hdvd_i : Fintype.card (S i) ∣ L :=
          Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hpos_i, hcard i⟩)
        exact Nat.mul_div_cancel' hdvd_i
      have hLi_pos : ∀ i : Fin n, 0 < L_i i := by
        intro i
        by_contra h0
        have hLi0 : L_i i = 0 := by omega
        have := hmul_Li i
        rw [hLi0, mul_zero] at this
        omega
      let e_i : ∀ i : Fin n, ZMod L ≃ S i × Fin (L_i i) := fun i ↦
        Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, hmul_Li i])
      let liftProj (z : Fin n → ZMod L) : ∀ i, S i := fun i ↦ (e_i i (z i)).1
      -- Prove `juntaDegDist d (f ∘ liftProj) = juntaDegDist d f` (`main.tex` L1142–1155)!
      have hdist_eq : ∀ f : (∀ i, S i) → G,
          juntaDegDist d (f ∘ liftProj) = juntaDegDist d f := by
        intro f
        let B_type := ∀ i : Fin n, Fin (L_i i)
        have : Nonempty B_type := ⟨fun i ↦ ⟨0, hLi_pos i⟩⟩
        let splitEquiv : (Fin n → ZMod L) ≃ (∀ i, S i) × B_type :=
          { toFun := fun z ↦ (fun i ↦ (e_i i (z i)).1, fun i ↦ (e_i i (z i)).2)
            invFun := fun ⟨x, b⟩ i ↦ (e_i i).symm (x i, b i)
            left_inv := fun z ↦ funext fun i ↦ by simp
            right_inv := fun ⟨x, b⟩ ↦ Prod.ext (funext fun i ↦ by simp) (funext fun i ↦ by simp) }
        have hrel_lift : ∀ g₁ g₂ : (∀ i, S i) → G,
            relDist (g₁ ∘ liftProj) (g₂ ∘ liftProj) = relDist g₁ g₂ := by
          intro g₁ g₂
          rw [relDist_eq_div, relDist_eq_div]
          unfold hammingDist
          have hc_dom : Fintype.card (Fin n → ZMod L) =
              Fintype.card (∀ i, S i) * Fintype.card B_type := by
            rw [Fintype.card_congr splitEquiv, Fintype.card_prod]
          have hc_ham : (Finset.univ.filter fun z : Fin n → ZMod L ↦
              (g₁ ∘ liftProj) z ≠ (g₂ ∘ liftProj) z).card =
              (Finset.univ.filter fun x : ∀ i, S i ↦ g₁ x ≠ g₂ x).card *
                Fintype.card B_type := by
            have h1 : (Finset.univ.filter fun z : Fin n → ZMod L ↦
                (g₁ ∘ liftProj) z ≠ (g₂ ∘ liftProj) z).card =
                ((Finset.univ.filter fun x : ∀ i, S i ↦ g₁ x ≠ g₂ x) ×ˢ
                  (Finset.univ : Finset B_type)).card := by
              refine Finset.card_bij (fun z _ ↦ splitEquiv z)
                (fun z hz ↦ Finset.mem_product.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩,
                    Finset.mem_univ _⟩)
                (fun _ _ _ _ h ↦ splitEquiv.injective h)
                (fun ⟨x, b⟩ hp ↦ ⟨splitEquiv.symm (x, b),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    have h0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
                    have hlp : liftProj (splitEquiv.symm (x, b)) = x :=
                      funext fun i ↦ by dsimp [liftProj, splitEquiv]; rw [(e_i i).apply_symm_apply]
                    simpa [Function.comp_apply, hlp] using h0⟩,
                  splitEquiv.apply_symm_apply (x, b)⟩)
            rw [h1, Finset.card_product, Finset.card_univ]
          rw [hc_ham, hc_dom]
          push_cast
          exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        apply le_antisymm
        · obtain ⟨g, hg_deg, hg_dist⟩ :=
            exists_mem_relDistToSet_eq f (juntaDegFamily_nonempty (Fin n) S G d)
          have hg_lift : g ∘ liftProj ∈ juntaDegFamily (Fin n) (fun _ ↦ ZMod L) G d :=
            hg_deg.comp_subst (T := fun _ ↦ ZMod L) id (fun i z ↦ (e_i i z).1)
          calc juntaDegDist d (f ∘ liftProj)
            _ ≤ relDist (f ∘ liftProj) (g ∘ liftProj) :=
                relDistToSet_le_of_mem (f ∘ liftProj) hg_lift
            _ = relDist f g := hrel_lift f g
            _ = juntaDegDist d f := hg_dist
        · obtain ⟨h, hh_deg, hh_dist⟩ :=
            exists_mem_relDistToSet_eq (f ∘ liftProj)
              (juntaDegFamily_nonempty (Fin n) (fun _ ↦ ZMod L) G d)
          change relDist (f ∘ liftProj) h = juntaDegDist d (f ∘ liftProj) at hh_dist
          let h_b (b : B_type) (x : ∀ i, S i) : G := h (fun i ↦ (e_i i).symm (x i, b i))
          have hhb_deg : ∀ b : B_type, h_b b ∈ juntaDegFamily (Fin n) S G d :=
            fun b ↦ hh_deg.comp_subst (T := S) id (fun i a ↦ (e_i i).symm (a, b i))
          -- Expectation identity: `(1 / |B_type|) * ∑ b, relDist f (h_b b) = relDist (f ∘ liftProj)
          -- h`!
          have hav_eq : (1 / (Fintype.card B_type : ℝ)) *
              (∑ b : B_type, relDist f (h_b b)) = relDist (f ∘ liftProj) h := by
            simp_rw [relDist_eq_div]
            unfold hammingDist
            have hc_dom : Fintype.card (Fin n → ZMod L) =
                Fintype.card (∀ i, S i) * Fintype.card B_type := by
              rw [Fintype.card_congr splitEquiv, Fintype.card_prod]
            have hsum_ham :
                (∑ b : B_type, (Finset.univ.filter fun x : ∀ i, S i ↦ f x ≠ h_b b x).card) =
                (Finset.univ.filter fun z : Fin n → ZMod L ↦ (f ∘ liftProj) z ≠ h z).card := by
              simp_rw [Finset.card_filter]
              rw [Finset.sum_comm, ← Fintype.sum_prod_type']
              symm
              refine Fintype.sum_equiv splitEquiv _ _ fun z ↦ ?_
              dsimp [liftProj, h_b, splitEquiv]
              have hinv : (fun i ↦ (e_i i).symm ((e_i i (z i)).1, (e_i i (z i)).2)) = z :=
                funext fun i ↦ by simp
              simp only [hinv]
            rw [← Finset.sum_div, ← Nat.cast_sum, hsum_ham, hc_dom]
            push_cast
            have hB_pos : (0 : ℝ) < (Fintype.card B_type : ℝ) := by exact_mod_cast Fintype.card_pos
            have hS_pos : (0 : ℝ) < (Fintype.card (∀ i, S i) : ℝ) := by
              exact_mod_cast Fintype.card_pos
            field_simp
          rw [← hh_dist, ← hav_eq]
          have hB_pos : (0 : ℝ) < (Fintype.card B_type : ℝ) := by exact_mod_cast Fintype.card_pos
          calc juntaDegDist d f
            _ = (1 / (Fintype.card B_type : ℝ)) * ∑ _b : B_type, juntaDegDist d f := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
            _ ≤ (1 / (Fintype.card B_type : ℝ)) * ∑ b : B_type, relDist f (h_b b) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun b _ ↦ relDistToSet_le_of_mem f (hhb_deg b))
                  (by positivity)
      -- Pull back the symmetric `ZMod L` tester from `theorem_1_1_symmetric_junta`!
      obtain ⟨⟨T_L, hTL_comp, hTL_sound⟩, _⟩ :=
        theorem_1_1_symmetric_junta (s := L) (d := d) (n := n)
          (fun _ ↦ ZMod L) (fun _ ↦ ZMod.card L) G
      let T_gen : LocalTester (∀ i, S i) G (symJuntaQueryComplexity L d) :=
        ⟨T_L.dist.map (QueryRule.pullback liftProj)⟩
      have hTgen_acc : ∀ f : (∀ i, S i) → G,
          T_gen.acceptProb f = T_L.acceptProb (f ∘ liftProj) := by
        intro f; dsimp [T_gen]; rw [NonAdaptiveTester.acceptProb_map_rule]; rfl
      have hTgen_rej : ∀ f : (∀ i, S i) → G,
          T_gen.rejectProb f = T_L.rejectProb (f ∘ liftProj) := by
        intro f
        rw [NonAdaptiveTester.rejectProb_eq_one_sub_acceptProb,
          NonAdaptiveTester.rejectProb_eq_one_sub_acceptProb, hTgen_acc f]
      unfold genJuntaQueryComplexity
      change IsNonAdaptiveQLocallyTestable (juntaDegFamily (Fin n) S G d)
        (symJuntaQueryComplexity L d)
      refine ⟨T_gen, fun f hf ↦ ?_, fun f hf ↦ ?_⟩
      · rw [hTgen_acc f]
        exact hTL_comp (f ∘ liftProj) (hf.comp_subst (T :=
          fun _ ↦ ZMod L) id (fun i z ↦ (e_i i z).1))
      · rw [hTgen_rej f]
        have hnot_lift : f ∘ liftProj ∉ juntaDegFamily (Fin n) (fun _ ↦ ZMod L) G d := by
          intro hmem
          have h0 := (relDistToSet_eq_zero_iff (f ∘ liftProj)
            (juntaDegFamily_nonempty _ (fun _ ↦ ZMod L) G d)).mpr hmem
          change juntaDegDist d (f ∘ liftProj) = 0 at h0
          rw [hdist_eq f] at h0
          exact hf ((relDistToSet_eq_zero_iff f (juntaDegFamily_nonempty _ S G d)).mp h0)
        calc relDistToSet f (juntaDegFamily (Fin n) S G d) / 2
          _ = relDistToSet (f ∘ liftProj) (juntaDegFamily (Fin n) (fun _ ↦ ZMod L) G d) / 2 := by
              change juntaDegDist d f / 2 = juntaDegDist d (f ∘ liftProj) / 2
              rw [hdist_eq f]
          _ ≤ T_L.rejectProb (f ∘ liftProj) := hTL_sound (f ∘ liftProj) hnot_lift
  exact ⟨hna, hna.toAdaptive⟩

/-- **Corollary 1.2 (Real-Valued Fourier-Degree Testability, Section 1.1 L110)**:
for any finite nonempty domain `Ω`, any orthonormal 1D Fourier basis `B : OrthonormalOneDimBasis Ω`,
and `d n : ℕ`, the family of real-valued functions `f : (Fin n → Ω) → ℝ` of Fourier-degree at most
`d` is non-adaptively (and adaptively) one-sided locally testable in
`symJuntaQueryComplexity (Fintype.card Ω) d = s ^ O(s^2 d)` queries (`s = |Ω|`). -/
theorem corollary_1_2_fourier_degree_testable {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (B : OrthonormalOneDimBasis Ω) (d n : ℕ) :
    let FourierFamR : Set ((Fin n → Ω) → ℝ) :=
      {f | B.fourierDegree (fun x ↦ (f x : ℂ)) ≤ d}
    IsNonAdaptiveQLocallyTestable FourierFamR
      (symJuntaQueryComplexity (Fintype.card Ω) d) ∧
    IsQLocallyTestable FourierFamR
      (symJuntaQueryComplexity (Fintype.card Ω) d) := by
  classical
  dsimp only
  have hfam_eq : ({f : (Fin n → Ω) → ℝ | B.fourierDegree (fun x ↦ (f x : ℂ)) ≤ d}) =
      juntaDegFamily (Fin n) (fun _ ↦ Ω) ℝ d := by
    ext f
    simp only [Set.mem_ofPred_eq, mem_juntaDegFamily_iff, fourierDegree_real_eq_juntaDegree,
      PaperLib.Coding.juntaDegree_le_iff]
  rw [hfam_eq]
  exact theorem_1_1_symmetric_junta (fun _ ↦ Ω) (fun _ ↦ rfl) ℝ

/-- **Corollary 1.2, Footnote 1 (Complex-Valued Fourier-Degree Testability, Section 1.1 L110)**:
the family of complex-valued functions `f : (Fin n → Ω) → ℂ` of Fourier-degree at most `d` is
non-adaptively (and adaptively) one-sided locally testable in
`symJuntaQueryComplexity (Fintype.card Ω) d = s ^ O(s^2 d)` queries. -/
theorem corollary_1_2_fourier_degree_complex {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (B : OrthonormalOneDimBasis Ω) (d n : ℕ) :
    let FourierFamC : Set ((Fin n → Ω) → ℂ) := {f | B.fourierDegree f ≤ d}
    IsNonAdaptiveQLocallyTestable FourierFamC
      (symJuntaQueryComplexity (Fintype.card Ω) d) ∧
    IsQLocallyTestable FourierFamC
      (symJuntaQueryComplexity (Fintype.card Ω) d) := by
  classical
  dsimp only
  have hfam_eq : ({f : (Fin n → Ω) → ℂ | B.fourierDegree f ≤ d}) =
      juntaDegFamily (Fin n) (fun _ ↦ Ω) ℂ d := by
    ext f
    simp only [Set.mem_ofPred_eq, mem_juntaDegFamily_iff,
      OrthonormalOneDimBasis.fourierDegree_le_iff_isJuntaDegreeLE]
  rw [hfam_eq]
  exact theorem_1_1_symmetric_junta (fun _ ↦ Ω) (fun _ ↦ rfl) ℂ

/-! ### 2. Theorem 1.5 (`thm:impossible`): Degree-Testing Impossibility Over General Grids -/

/-- **Theorem 1.5, Quantitative Query Lower Bound (`thm:impossible`, Section 1.1 L130 & Section 5.2
L1165–1202)**: for every `n ≥ 1`, there exist a prime `p ≥ n + 2` (providing the finite field
`F = ZMod p`) and subsets `S : Fin n → Finset (ZMod p)` of constant cardinality `3`
(`∀ i, (S i).card = 3`) such that ANY `q`-query local tester (even adaptive) for `gridDegFamily S 1`
must satisfy `n ≤ 6 * 3 ^ q` (i.e., `q = Ω(log n)`). -/
theorem theorem_1_5_impossible_quantitative {n : ℕ} (hn : 1 ≤ n) :
    ∃ (p : ℕ) (_ : Fact (Nat.Prime p)) (S : Fin n → Finset (ZMod p)),
      (∀ i : Fin n, (S i).card = 3) ∧
      ∀ q : ℕ, IsQLocallyTestable (gridDegFamily S 1) q → n ≤ 6 * 3 ^ q := by
  classical
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (n + 2)
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp_ge3 : 3 ≤ p := by omega
  let a_val (i : Fin n) : ZMod p := ((i.1 + 2 : ℕ) : ZMod p)
  have ha_val_eq : ∀ i : Fin n, (a_val i).val = i.1 + 2 :=
    fun i ↦ ZMod.val_natCast_of_lt (by omega)
  have ha_ne0 : ∀ i : Fin n, a_val i ≠ 0 := by
    intro i h0
    have := ha_val_eq i
    rw [h0, ZMod.val_zero] at this
    omega
  have ha_ne1 : ∀ i : Fin n, a_val i ≠ 1 := by
    have : Fact (1 < p) := ⟨by omega⟩
    intro i h1
    have := ha_val_eq i
    rw [h1, ZMod.val_one p] at this
    omega
  have ha_inj : Function.Injective a_val := by
    intro i j hEq
    have h1 := (ha_val_eq i).symm.trans (congrArg ZMod.val hEq |>.trans (ha_val_eq j))
    exact Fin.ext (by omega)
  let S (i : Fin n) : Finset (ZMod p) := {0, 1, a_val i}
  have hS_card : ∀ i : Fin n, (S i).card = 3 := by
    intro i
    have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
    have h0_not : (0 : ZMod p) ∉ ({1, a_val i} : Finset (ZMod p)) := by
      simp [h01, (ha_ne0 i).symm]
    have h1_not : (1 : ZMod p) ∉ ({a_val i} : Finset (ZMod p)) := by
      simp [(ha_ne1 i).symm]
    dsimp [S]
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_insert_of_notMem h1_not,
      Finset.card_singleton]
  refine ⟨p, ⟨hp_prime⟩, S, hS_card, fun q htest ↦ ?_⟩
  let D := ∀ i : Fin n, S i
  -- Package `gridDegFamily S 1` as an `F`-linear `Submodule (ZMod p) (D → ZMod p)`.
  let C_deg1 : Submodule (ZMod p) (D → ZMod p) :=
    { carrier := gridDegFamily S 1
      zero_mem' := ⟨0, by simp, fun _ ↦ by simp⟩
      add_mem' := fun {f₁ f₂} ⟨P₁, hd₁, he₁⟩ ⟨P₂, hd₂, he₂⟩ ↦
        ⟨P₁ + P₂, (MvPolynomial.totalDegree_add P₁ P₂).trans (max_le hd₁ hd₂),
          fun x ↦ by simp [he₁ x, he₂ x]⟩
      smul_mem' := fun r {f} ⟨P, hd, he⟩ ↦
        ⟨MvPolynomial.C r * P,
          (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hd),
          fun x ↦ by simp [he x]⟩ }
  rcases htest with ⟨T, hT_comp, hT_sound⟩
  have : Nonempty D := ⟨fun i ↦ ⟨0, by simp [S]⟩⟩
  obtain ⟨T', hT'_rule, _, hT'_rej⟩ :=
    exists_nonAdaptiveTester_of_adaptiveTester_submodule C_deg1 T hT_comp
  -- Define `g_i(x) = x_i * (x_i - 1)` for `i : Fin n` (`main.tex` L1189).
  let g_i (i : Fin n) (x : D) : ZMod p := (x i).1 * ((x i).1 - 1)
  -- Step 1: Prove `1 / 3 ≤ relDistToSet (g_i i) (C_deg1 : Set (D → ZMod p))` for every `i : Fin n`!
  have hg_far : ∀ i : Fin n, (1 / 3 : ℝ) ≤ relDistToSet (g_i i) (C_deg1 : Set (D → ZMod p)) := by
    intro i
    -- Show `3 ^ (n - 1) ≤ hammingDist (g_i i) c` for EVERY `c ∈ C_deg1`!
    have hcard_D : Fintype.card D = 3 ^ n := by
      dsimp [D]; rw [Fintype.card_pi]; simp_rw [Fintype.card_coe, hS_card]; simp
    have hham_ge : ∀ c ∈ (C_deg1 : Set (D → ZMod p)), 3 ^ (n - 1) ≤ hammingDist (g_i i) c := by
      rintro c ⟨P, hP_deg, hP_ev⟩
      let Rest := ∀ k : {k : Fin n // k ≠ i}, S k.1
      have hcard_Rest : Fintype.card Rest = 3 ^ (n - 1) := by
        dsimp [Rest]; rw [Fintype.card_pi]; simp_rw [Fintype.card_coe, hS_card]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
          Fintype.card_fin, Fintype.card_unique]
      -- On every fiber `u : Rest`, `c` is affine in `z : S i`, so `g_i i` and `c` differ at ≥ 1 of
      -- `{0, 1, a_val i}`!
      let glue (u : Rest) (z : S i) : D := fun k ↦
        if hk : k = i then hk ▸ z else u ⟨k, hk⟩
      have hglue_i : ∀ (u : Rest) (z : S i), (glue u z i).1 = z.1 := by
        intro u z; simp [glue]
      have hglue_ne : ∀ (u : Rest) (z : S i) (k : Fin n) (hk : k ≠ i),
          (glue u z k).1 = (u ⟨k, hk⟩).1 := by
        intro u z k hk; simp [glue, hk]
      have hfiber_disagree : ∀ u : Rest, ∃ z : S i, g_i i (glue u z) ≠ c (glue u z) := by
        intro u
        by_contra hall_eq
        push Not at hall_eq
        -- Express `z ↦ eval (glue u z) P` as `α_u + β_u * z.1` (since `P.totalDegree ≤ 1`)!
        have haffine : ∃ α_u β_u : ZMod p, ∀ z : S i,
            c (glue u z) = α_u + β_u * z.1 := by
          let α_u : ZMod p := ∑ m ∈ P.support.filter (fun m ↦ m i = 0),
            P.coeff m * ∏ k : {k : Fin n // k ≠ i}, (u k).1 ^ (m k.1)
          let β_u : ZMod p := P.coeff (Finsupp.single i 1)
          refine ⟨α_u, β_u, fun z ↦ ?_⟩
          conv_lhs =>
            rw [← hP_ev (glue u z), P.as_sum, map_sum,
              ← Finset.sum_filter_add_sum_filter_not P.support (fun m ↦ m i = 0)]
          congr 1
          · refine Finset.sum_congr rfl fun m hm ↦ ?_
            rcases Finset.mem_filter.mp hm with ⟨_, hmi0⟩
            rw [MvPolynomial.eval_monomial]
            congr 1
            rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hmi0, pow_zero, one_mul]
            refine Finset.prod_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp hk).1⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
              (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
              (fun k hk ↦ by
                have hne := (Finset.mem_erase.mp hk).1
                rw [gridPointToFun_val, hglue_ne u z k hne])
          · -- Every `m ∈ P.support` with `m i ≠ 0` has `m.sum ≤ 1`, hence `m = Finsupp.single i 1`!
            have hsub_single : P.support.filter (fun m ↦ ¬ m i = 0) ⊆ {Finsupp.single i 1} := by
              intro m hm
              rcases Finset.mem_filter.mp hm with ⟨hmP, hmi_ne⟩
              have hle1 : (m.sum fun _ e ↦ e) ≤ 1 :=
                (Finset.le_sup (f := fun v : Fin n →₀ ℕ ↦ v.sum fun _ e ↦ e) hmP).trans hP_deg
              rw [Finset.mem_singleton]
              ext k
              by_cases hki : k = i
              · subst hki
                have h1 : m k ≤ (m.sum fun _ e ↦ e) :=
                  Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _)
                    (Finsupp.mem_support_iff.mpr hmi_ne)
                rw [Finsupp.single_eq_same]; omega
              · rw [Finsupp.single_eq_of_ne hki]
                by_contra hmk_ne
                have h2 : m i + m k ≤ (m.sum fun _ e ↦ e) := by
                  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
                  have hpair : ({i, k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
                  have hs := Finset.sum_le_sum_of_subset_of_nonneg
                    (f := fun j ↦ m j) hpair (fun _ _ _ ↦ Nat.zero_le _)
                  rwa [Finset.sum_pair (Ne.symm hki)] at hs
                omega
            by_cases hmem_s : Finsupp.single i 1 ∈ P.support
            · have hfeq : P.support.filter (fun m ↦ ¬ m i = 0) = {Finsupp.single i 1} :=
                Finset.Subset.antisymm hsub_single (Finset.singleton_subset_iff.mpr
                  (Finset.mem_filter.mpr ⟨hmem_s, by
                    rw [Finsupp.single_eq_same]; exact one_ne_zero⟩))
              rw [hfeq, Finset.sum_singleton, MvPolynomial.eval_monomial,
                Finsupp.prod_single_index
                  (h := fun k_1 e ↦ gridPointToFun (glue u z) k_1 ^ e) (pow_zero _),
                pow_one]
              dsimp [β_u]
              rw [gridPointToFun_val, hglue_i]
            · have hfeq : P.support.filter (fun m ↦ ¬ m i = 0) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro m hm
                have hs := Finset.mem_singleton.mp (hsub_single hm)
                subst hs
                exact hmem_s (Finset.mem_filter.mp hm).1
              rw [hfeq, Finset.sum_empty]
              dsimp [β_u]
              rw [MvPolynomial.notMem_support_iff.mp hmem_s, zero_mul]
        rcases haffine with ⟨α_u, β_u, haff⟩
        let z0 : S i := ⟨0, by simp [S]⟩
        let z1 : S i := ⟨1, by simp [S]⟩
        let za : S i := ⟨a_val i, by simp [S]⟩
        have he0 := (hall_eq z0).trans (haff z0)
        have he1 := (hall_eq z1).trans (haff z1)
        have hea := (hall_eq za).trans (haff za)
        simp only [g_i, hglue_i, z0, z1, za, zero_mul, sub_self, mul_zero] at he0 he1 hea
        have hα0 : α_u = 0 := by linear_combination -he0
        have hβ0 : β_u = 0 := by linear_combination -he1 + he0
        rw [hα0, hβ0, zero_mul, add_zero] at hea
        have hprod_ne : a_val i * (a_val i - 1) ≠ 0 :=
          mul_ne_zero (ha_ne0 i) (sub_ne_zero.mpr (ha_ne1 i))
        exact hprod_ne hea
      choose z_bad hz_bad using hfiber_disagree
      rw [← hcard_Rest, ← Finset.card_univ]
      unfold hammingDist
      refine Finset.card_le_card_of_injOn (fun u ↦ glue u (z_bad u))
        (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_bad u⟩)
        (fun u₁ _ u₂ _ hEq ↦ funext fun ⟨k, hk⟩ ↦ Subtype.ext (by
          have h1 := hglue_ne u₁ (z_bad u₁) k hk
          have h2 := hglue_ne u₂ (z_bad u₂) k hk
          rw [← h1, ← h2]
          exact congrArg Subtype.val (congrFun hEq k)))
    -- Take `sInf` over `C_deg1`!
    rw [relDistToSet_eq_sInf_div, hcard_D]
    push_cast
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hinf_ge : 3 ^ (n - 1) ≤ sInf (hammingDist (g_i i) '' (C_deg1 : Set (D → ZMod p))) :=
      le_csInf ⟨hammingDist (g_i i) 0, 0, C_deg1.zero_mem, rfl⟩
        (fun m ⟨c, hc, hEq⟩ ↦ hEq ▸ hham_ge c hc)
    have h3pow : (3 : ℝ) ^ n = 3 * (3 : ℝ) ^ (n - 1) := by
      have : n = 1 + (n - 1) := by omega
      conv_lhs => rw [this, pow_add, pow_one]
    have hinf_r : ((3 : ℝ) ^ (n - 1)) ≤
        ((sInf (hammingDist (g_i i) '' (C_deg1 : Set (D → ZMod p))) : ℕ) : ℝ) := by
      exact_mod_cast hinf_ge
    linarith
  -- Step 2: Deduce `1 / 6 ≤ T'.rejectProb (g_i i)` for every `i : Fin n`!
  have hT'_rej_ge : ∀ i : Fin n, (1 / 6 : ℝ) ≤ T'.rejectProb (g_i i) := by
    intro i
    have hshift_far : ∀ c : C_deg1,
        (1 / 3 : ℝ) ≤ relDistToSet (g_i i + c.1) (C_deg1 : Set (D → ZMod p)) := by
      intro c
      have heq_set : hammingDist (g_i i + c.1) '' (C_deg1 : Set (D → ZMod p)) =
          hammingDist (g_i i) '' (C_deg1 : Set (D → ZMod p)) := by
        ext m; simp only [Set.mem_image]
        constructor
        · rintro ⟨h, hh, rfl⟩
          refine ⟨h - c.1, C_deg1.sub_mem hh c.2, ?_⟩
          unfold hammingDist; congr 1; ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.sub_apply]
          exact not_congr ⟨fun hEq ↦ by linear_combination hEq,
            fun hEq ↦ by linear_combination hEq⟩
        · rintro ⟨h, hh, rfl⟩
          refine ⟨h + c.1, C_deg1.add_mem hh c.2, ?_⟩
          unfold hammingDist; congr 1; ext x; simp
      refine (hg_far i).trans_eq (relDistToSet_congr heq_set.symm rfl)
    have hshift_not_mem : ∀ c : C_deg1, g_i i + c.1 ∉ (C_deg1 : Set (D → ZMod p)) := by
      intro c hmem
      have h0 := (relDistToSet_eq_zero_iff (g_i i + c.1) ⟨0, C_deg1.zero_mem⟩).mpr hmem
      linarith [hshift_far c]
    have hC_pos : (0 : ℝ) < (Fintype.card C_deg1 : ℝ) := by exact_mod_cast Fintype.card_pos
    calc (1 / 6 : ℝ)
      _ = (1 / (Fintype.card C_deg1 : ℝ)) * ∑ _c : C_deg1, ((1 / 3 : ℝ) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp; norm_num
      _ ≤ (1 / (Fintype.card C_deg1 : ℝ)) * ∑ c : C_deg1, T.rejectProb (g_i i + c.1) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun c _ ↦
              (div_le_div_of_nonneg_right (hshift_far c) (by norm_num)).trans
                (hT_sound (g_i i + c.1) (hshift_not_mem c)))
            (by positivity)
      _ ≤ T'.rejectProb (g_i i) := hT'_rej (g_i i)
  -- Step 3: For every `R ∈ T'.dist.support`, at most `3 ^ q` indices `i : Fin n` have
  -- `R.accepts (g_i i) = false` (`main.tex` L1185–1197)!
  let zeta (b : ZMod p) : Fin 3 :=
    if b = 0 then 0 else if b = 1 then 1 else 2
  have hrule_card_bad : ∀ R ∈ T'.dist.support,
      (Finset.univ.filter fun i : Fin n ↦ R.accepts (g_i i) = false).card ≤ 3 ^ q := by
    intro R hR
    let pat (i : Fin n) : Fin q → Fin 3 := fun r ↦ zeta (R.queries r i).1
    -- If `i ≠ j` have `pat i = pat j`, `R` MUST accept `g_i i`!
    have hpat_inj : Set.InjOn pat
        (Finset.univ.filter fun i : Fin n ↦ R.accepts (g_i i) = false) := by
      intro i hi j hj hpat_eq
      by_contra hij_ne
      have hrej_i : R.accepts (g_i i) = false := (Finset.mem_filter.mp hi).2
      -- Construct `c_ij(x) = (a_i(a_i - 1) / (a_i - a_j)) * (x_i - x_j) ∈ C_deg1`!
      let coeff_ij : ZMod p := (a_val i * (a_val i - 1)) / (a_val i - a_val j)
      let c_ij (x : D) : ZMod p := coeff_ij * ((x i).1 - (x j).1)
      have hcij_mem : c_ij ∈ C_deg1 := by
        refine ⟨MvPolynomial.C coeff_ij * (MvPolynomial.X i - MvPolynomial.X j), ?_,
          fun x ↦ by simp [c_ij, gridPointToFun_val]⟩
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
          simp [MvPolynomial.totalDegree_X]
      have hcij_agree : c_ij ∘ R.queries = g_i i ∘ R.queries := by
        ext r
        simp only [Function.comp_apply, c_ij, g_i]
        have hpr := congrFun hpat_eq r
        dsimp [pat, zeta] at hpr
        have hmem_i : (R.queries r i).1 ∈ ({0, 1, a_val i} : Finset (ZMod p)) := (R.queries r i).2
        have hmem_j : (R.queries r j).1 ∈ ({0, 1, a_val j} : Finset (ZMod p)) := (R.queries r j).2
        rcases Finset.mem_insert.mp hmem_i with hxi0 | hxi_rest
        · rw [hxi0] at hpr ⊢
          simp only [↓reduceIte] at hpr
          by_cases hxj0 : (R.queries r j).1 = 0
          · rw [hxj0]; ring
          · by_cases hxj1 : (R.queries r j).1 = 1
            · simp [hxj1] at hpr
            · simp [hxj0, hxj1] at hpr
        · rcases Finset.mem_insert.mp hxi_rest with hxi1 | hxia
          · have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
            rw [hxi1] at hpr ⊢
            simp only [h10, ↓reduceIte] at hpr
            by_cases hxj0 : (R.queries r j).1 = 0
            · simp [hxj0] at hpr
            · by_cases hxj1 : (R.queries r j).1 = 1
              · rw [hxj1]; ring
              · simp [hxj0, hxj1] at hpr
          · rw [Finset.mem_singleton] at hxia
            rw [hxia] at hpr ⊢
            simp only [ha_ne0 i, ha_ne1 i, ↓reduceIte] at hpr
            rcases Finset.mem_insert.mp hmem_j with hxj0 | hxj_rest
            · simp [hxj0] at hpr
            · rcases Finset.mem_insert.mp hxj_rest with hxj1 | hxja
              · have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
                simp [hxj1, h10] at hpr
              · rw [Finset.mem_singleton] at hxja
                rw [hxja]
                dsimp [coeff_ij]
                have hdiff_ne : a_val i - a_val j ≠ 0 :=
                  sub_ne_zero.mpr (ha_inj.ne hij_ne)
                exact div_mul_cancel₀ _ hdiff_ne
      have hacc_true := hT'_rule R hR (g_i i) ⟨c_ij, hcij_mem, hcij_agree⟩
      rw [hacc_true] at hrej_i
      exact Bool.false_ne_true hrej_i.symm
    calc (Finset.univ.filter fun i : Fin n ↦ R.accepts (g_i i) = false).card
      _ ≤ (Finset.univ : Finset (Fin q → Fin 3)).card :=
          Finset.card_le_card_of_injOn pat (fun _ _ ↦ Finset.mem_univ _) hpat_inj
      _ = 3 ^ q := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  -- Step 4: Average `T'.rejectProb (g_i i)` over `i : Fin n` to conclude `n ≤ 6 * 3 ^ q`!
  let RuleT := QueryRule D (ZMod p) q
  have : Fintype RuleT := Fintype.ofEquiv
    ((Fin q → D) × ((Fin q → ZMod p) → Bool))
    { toFun := fun ⟨qs, dv⟩ ↦ ⟨qs, dv⟩
      invFun := fun R ↦ (R.queries, R.decideView)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_rej_le : ∑ i : Fin n, T'.rejectProb (g_i i) ≤ ((3 : ℝ) ^ q) := by
    simp_rw [NonAdaptiveTester.rejectProb_eq_sum_fintype]
    rw [Finset.sum_comm]
    have hper_R : ∀ R : RuleT,
        (T'.dist R).toReal *
            (∑ i : Fin n, if R.accepts (g_i i) = false then (1 : ℝ) else 0) ≤
          (T'.dist R).toReal * ((3 : ℝ) ^ q) := by
      intro R
      by_cases hR : R ∈ T'.dist.support
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hrule_card_bad R hR
      · have h0 : T'.dist R = 0 := (T'.dist.apply_eq_zero_iff R).mpr hR
        simp [h0]
    calc ∑ R : RuleT, ∑ i : Fin n,
          (T'.dist R).toReal * (if R.accepts (g_i i) = false then (1 : ℝ) else 0)
      _ = ∑ R : RuleT,
            (T'.dist R).toReal *
              (∑ i : Fin n, if R.accepts (g_i i) = false then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun R _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ R : RuleT, (T'.dist R).toReal * ((3 : ℝ) ^ q) :=
          Finset.sum_le_sum fun R _ ↦ hper_R R
      _ = (∑ R : RuleT, (T'.dist R).toReal) * ((3 : ℝ) ^ q) := (Finset.sum_mul _ _ _).symm
      _ = 1 * ((3 : ℝ) ^ q) := by
          congr 1
          have htsum : ∑' R : RuleT, T'.dist R = 1 := T'.dist.tsum_coe
          rw [tsum_fintype] at htsum
          rw [← ENNReal.toReal_sum (fun R _ ↦ T'.dist.apply_ne_top R), htsum, ENNReal.toReal_one]
      _ = ((3 : ℝ) ^ q) := one_mul _
  have hsum_rej_ge : (n : ℝ) * (1 / 6 : ℝ) ≤ ∑ i : Fin n, T'.rejectProb (g_i i) := by
    calc (n : ℝ) * (1 / 6 : ℝ)
      _ = ∑ _i : Fin n, (1 / 6 : ℝ) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, T'.rejectProb (g_i i) := Finset.sum_le_sum fun i _ ↦ hT'_rej_ge i
  have hn_le : (n : ℝ) ≤ 6 * ((3 : ℝ) ^ q) := by linarith
  exact_mod_cast hn_le

/-- **Theorem 1.5 (`thm:impossible`, Impossibility of `O(1)`-Query Degree Testing Over General
Size-`3` Grids, Section 1.1 L130–133)**: there does NOT exist any constant query budget `q : ℕ`
that locally tests degree-`1` functions across all `n`-dimensional size-`3` product grids
`∏_{i : Fin n} S_i → F` (even over finite prime fields `ZMod p`). -/
theorem theorem_1_5_impossible :
    ¬ ∃ q : ℕ, ∀ (n : ℕ) (p : ℕ) [Fact (Nat.Prime p)] (S : Fin n → Finset (ZMod p)),
      (∀ i : Fin n, (S i).card = 3) →
      IsQLocallyTestable (gridDegFamily S 1) q := by
  rintro ⟨q, hq⟩
  let n := 6 * 3 ^ q + 1
  obtain ⟨p, hfact, S, hS_card, hlb⟩ :=
    theorem_1_5_impossible_quantitative (n := n) (Nat.le_add_left 1 _)
  have hle := hlb q (@hq n p hfact S hS_card)
  dsimp [n] at hle
  omega

/-! ### 3. Joint Non-Vacuity Witnesses on Non-Degenerate Intended-Domain Objects -/

/-- Non-vacuity witness for Theorems 1.1 & 3.3 and Corollary 1.2 on `n = 4 ≥ 2`, `s = 3 ≥ 2`,
`d = 1`: exhibits a concrete non-junta-degree-`1` function `f : (Fin 4 → ZMod 3) → ℤ`
(`f(x) = δ_1(x_0) * δ_1(x_1)`) with `juntaDegDist 1 f > 0` on which `juntaDegTester` rejects with
strictly positive probability, while `juntaDegFamily` is non-adaptively locally testable. -/
theorem witness_junta_and_fourier_testing_nonvacuous :
    ∃ (f : (Fin 4 → ZMod 3) → ℤ),
      ¬ IsJuntaDegreeLE 1 f ∧
      0 < juntaDegDist 1 f ∧
      IsNonAdaptiveQLocallyTestable (juntaDegFamily (Fin 4) (fun _ ↦ ZMod 3) ℤ 1)
        (symJuntaQueryComplexity 3 1) ∧
      IsNonAdaptiveQLocallyTestable
        {g : (Fin 4 → ZMod 3) → ℝ |
          (canonicalOrthonormalBasis (ZMod 3)).fourierDegree (fun x ↦ (g x : ℂ)) ≤ 1}
        (symJuntaQueryComplexity 3 1) := by
  let a_star : Fin 4 → ZMod 3 := ![1, 1, 0, 0]
  let c_star : (Fin 4 → ZMod 3) → ℤ := fun a ↦ if a = a_star then 1 else 0
  let f : (Fin 4 → ZMod 3) → ℤ := evalJuntaPoly 2 c_star
  have ha_wt : zmodWeight a_star = 2 := by
    rw [zmodWeight_eq_card_filter]
    decide +revert
  have hf_not1 : ¬ IsJuntaDegreeLE 1 f := by
    intro hf1
    have hcoeff1 : juntaPolyCoeff f a_star = 0 :=
      juntaPolyCoeff_eq_zero_of_hasJuntaDegreeLE hf1 (by omega)
    have hf2 : IsJuntaDegreeLE 2 f := hasJuntaDegreeLE_evalJuntaPoly 2 c_star
    have heq2 := evalJuntaPoly_juntaPolyCoeff hf2
    have hc := (evalJuntaPoly_eq_iff 2 (juntaPolyCoeff f) c_star).mp heq2 a_star (by omega)
    rw [hcoeff1] at hc
    dsimp [c_star] at hc
    simp at hc
  have hdist_pos : 0 < juntaDegDist 1 f := by
    rcases eq_or_lt_of_le (relDistToSet_nonneg f (juntaDegFamily (Fin 4) (fun _ ↦ ZMod 3) ℤ 1))
      with h0 | hpos
    · exfalso
      exact hf_not1 ((relDistToSet_eq_zero_iff f
        (juntaDegFamily_nonempty (Fin 4) (fun _ ↦ ZMod 3) ℤ 1)).mp h0.symm)
    · exact hpos
  exact ⟨f, hf_not1, hdist_pos,
    (theorem_1_1_symmetric_junta (fun _ : Fin 4 ↦ ZMod 3) (fun _ ↦ ZMod.card 3) ℤ).1,
    (by simpa [ZMod.card] using
      (corollary_1_2_fourier_degree_testable (canonicalOrthonormalBasis (ZMod 3)) 1 4).1)⟩

/-- Non-vacuity witness for Theorems 1.3 & 4.1 and Corollary 1.4 on `F = ZMod 5`, subset
`S = {0, 1, 2}` (`|S| = 3 ≥ 2`), `n = 3`, `d = 1`: exhibits a quadratic function `f(x) = x_0^2`
outside `gridDegFamily` (`polyDegDist 1 f > 0`) on which `degTester` rejects with strictly positive
probability. -/
theorem witness_low_degree_testing_nonvacuous :
    ∃ (S : Finset (ZMod 5)) (f : (Fin 3 → S) → ZMod 5),
      S = {0, 1, 2} ∧
      S.card = 3 ∧
      ¬ IsGridDegreeLE 1 f ∧
      0 < polyDegDist 1 f ∧
      IsNonAdaptiveQLocallyTestable (gridDegFamily (fun _ : Fin 3 ↦ S) 1)
        (degTestQueryComplexity S.card 1) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let S : Finset (ZMod 5) := {0, 1, 2}
  have hS_card : S.card = 3 := by decide +revert
  have hS_ne : S.Nonempty := ⟨0, by decide +revert⟩
  let P₂ : MvPolynomial (Fin 3) (ZMod 5) := MvPolynomial.X 0 ^ 2
  let f : (Fin 3 → S) → ZMod 5 := fun x ↦ (x 0).1 ^ 2
  have hf_not1 : ¬ IsGridDegreeLE 1 f := by
    rintro ⟨P₁, hP₁_deg, hP₁_ev⟩
    have hP₁_ind : ∀ i : Fin 3, P₁.degreeOf i ≤ S.card - 1 := by
      intro i
      rw [hS_card]
      exact (MvPolynomial.degreeOf_le_totalDegree P₁ i).trans (hP₁_deg.trans (by omega))
    have hP₂_ind : ∀ i : Fin 3, P₂.degreeOf i ≤ S.card - 1 := by
      intro i
      rw [hS_card]
      dsimp [P₂]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le fun m hm ↦ ?_
      rw [MvPolynomial.support_monomial] at hm
      simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hm
      subst hm
      by_cases hi : i = 0
      · subst hi; simp
      · rw [Finsupp.single_eq_of_ne hi]; exact Nat.zero_le _
    have hEq : P₁ = P₂ :=
      (exists_unique_mvPolynomial_of_grid_fun hS_ne f).unique
        ⟨hP₁_ind, hP₁_ev⟩
        ⟨hP₂_ind, fun x ↦ by simp [P₂, f, gridPointToFun_val]⟩
    have hdeg2 : P₂.totalDegree = 2 := by
      dsimp [P₂]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.totalDegree_monomial _ one_ne_zero,
        Finsupp.sum_single_index rfl]
    rw [hEq, hdeg2] at hP₁_deg
    omega
  have hdist_pos : 0 < polyDegDist 1 f := by
    have hne_fam : (gridDegFamily (fun _ : Fin 3 ↦ S) 1).Nonempty :=
      ⟨0, 0, by simp, fun _ ↦ by simp⟩
    have : Nonempty (Fin 3 → S) := ⟨fun _ ↦ ⟨hS_ne.choose, hS_ne.choose_spec⟩⟩
    rcases eq_or_lt_of_le (relDistToSet_nonneg f (gridDegFamily (fun _ : Fin 3 ↦ S) 1))
      with h0 | hpos
    · exfalso
      exact hf_not1 ((relDistToSet_eq_zero_iff f hne_fam).mp h0.symm)
    · exact hpos
  exact ⟨S, f, rfl, hS_card, hf_not1, hdist_pos, (theorem_1_3_deg_test hS_ne 1 3).1⟩

end Papers.arxiv_2305_04983
