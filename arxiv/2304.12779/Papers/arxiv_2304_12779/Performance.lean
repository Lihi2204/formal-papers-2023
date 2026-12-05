module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Gong, Zhi-Zhong Chen, Guohui Lin,
   Zhaohui Zhan, "An Approximation Algorithm for Covering Vertices by 4^+-Paths",
   arXiv:2304.12779, https://arxiv.org/abs/2304.12779. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12779.BoundingOpt

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Performance Analysis, Algorithm Summary, and Main Theorem (Notation 10, Fact 3, Lemmas 18–19,
Theorem 1)

This module formalizes Section 3.6 and Section 4 of Gong–Chen–Lin–Zhan (`arXiv:2304.12779`):

1. **Notation 10 (`fracPreceq`, `fracPreceqSet`, `setPreceqFrac`, `main.tex:1946`)** and
   `nota10_universal_counterexample` (Formalization Note 3: the literal universal quantifier
   `∀ a/b ∈ ℱ` in `main.tex:1959–1960` fails on Fact 3(2), whereas the intended existential reading
   holds across all of Fact 3 and Lemma 19).
2. **Fact 3 (`fact03`, `main.tex:1970`)**: all six component-class ratio bounds for `𝒦₀` through
   `𝒦₅` and `𝒦_{1,c}`, `𝒦_{2,c}`.
3. **Lemma 18 (`lemma18_le`, `lemma18_strict_of_opt_pos`, `main.tex:2027`)** and
   `lemma18_zero_counterexample` (Formalization Note 2: strict `< (35/22) alg(G)` fails when
   `opt(G) = 0`, demonstrated on `K₃ ⊔ K₂` on `Fin 5`, while `≤` holds unconditionally and `<` holds
   whenever `0 < opt(G)`).
4. **Lemma 19 (`lemma19`, `main.tex:2040`)**: charging-scheme proof giving `opt(G) ≤ r * alg(G)` in
   Step 4 when the ratio test exceeds `(5 / 7) * r`.
5. **Summary of the algorithm (`mpc4Approx`, `mpc4ApproxDepth`, `alg`, `main.tex:1880–1937`)** and
   **Theorem 1 (`thm01_approx`, `thm01_time_bound`, `main.tex:2115`)**: the recursive algorithm
   outputs a feasible `4⁺`-path packing with `opt(G) ≤ r * alg(G)` (`r = (15 + √505) / 20 < 1.874`)
   and recursion depth at most `|V(G)| / 5`, giving total running time `O(min(m^2 n^2, n^5))`.
6. **Non-vacuity witnesses (`witness_path6_opt`, `witness_path6_approx`)**: concrete non-degenerate
   intended-domain witness on a $6$-vertex path graph.

## Main definitions

- `fracPreceq`, `fracPreceqSet`, `fracPreceqSetUniversal`, `setPreceqFrac`: Notation 10.
- `RescueState.step4Alg`: Step 4 packing order `∑_{K ∈ 𝒦} effCompOpt(K)`.
- `mpc4Approx`, `mpc4ApproxDepth`, `alg`: complete recursive approximation algorithm (Steps 0–5).

## Main results

- `nota10_universal_counterexample`: Formalization Note 3 counterexample on `main.tex:1959–1960`.
- `fact03`: **Fact 3** (all six parts).
- `lemma18_le`, `lemma18_strict_of_opt_pos`, `lemma18_zero_counterexample`: **Lemma 18** and
  Formalization Note 2 counterexample on `K₃ ⊔ K₂`.
- `lemma19`: **Lemma 19**.
- `thm01_approx`, `thm01_time_bound`: **Theorem 1** (`opt(G) ≤ approxRatio * alg(G)`,
  `approxRatio < 1.874`, recursion depth `≤ n / 5`, and `O(min(m^2 n^2, n^5))` time bound).
-/

public section

namespace Papers.arxiv_2304_12779

open SimpleGraph

section Notation10AndFact03

variable {V : Type*}

/-- **Notation 10(1) (`nota10`, `main.tex:1953`)**:
`(s, opt) ⪯ (a, b)` iff `b ≤ opt` and `s ≤ a`. -/
def fracPreceq (s opt a b : ℝ) : Prop :=
  b ≤ opt ∧ s ≤ a

/-- Characterization of `fracPreceq`. -/
theorem fracPreceq_iff {s opt a b : ℝ} : fracPreceq s opt a b ↔ b ≤ opt ∧ s ≤ a := by rfl

/-- Comment to Notation 10 (`main.tex:1956`): `(s, opt) ⪯ (a, b)` implies `s / opt ≤ a / b`
(for `0 < b` and `0 ≤ s`). -/
theorem fracPreceq.div_le {s opt a b : ℝ} (h : fracPreceq s opt a b) (hb : 0 < b) (hs : 0 ≤ s) :
    s / opt ≤ a / b := by
  have hopt : 0 < opt := hb.trans_le h.1
  rw [div_le_div_iff₀ hopt hb]
  have h1 : s * b ≤ a * b := mul_le_mul_of_nonneg_right h.2 hb.le
  have h2 : a * b ≤ a * opt := mul_le_mul_of_nonneg_left h.1 (hs.trans h.2)
  exact h1.trans h2

/-- **Notation 10(2) (repaired existential form, `main.tex:1959`)**: `(s, opt) ⪯ ℱ` holds when
there exists `(a, b) ∈ ℱ` with `fracPreceq s opt a b`. -/
def fracPreceqSet (s opt : ℝ) (ℱ : Set (ℝ × ℝ)) : Prop :=
  ∃ p ∈ ℱ, fracPreceq s opt p.1 p.2

/-- Characterization of `fracPreceqSet`. -/
theorem fracPreceqSet_iff {s opt : ℝ} {ℱ : Set (ℝ × ℝ)} :
    fracPreceqSet s opt ℱ ↔ ∃ p ∈ ℱ, fracPreceq s opt p.1 p.2 := by rfl

/-- Literal universal reading of **Notation 10(2)** (`main.tex:1959–1960`, "for all `a/b ∈ ℱ`"). -/
def fracPreceqSetUniversal (s opt : ℝ) (ℱ : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ ℱ, fracPreceq s opt p.1 p.2

/-- **Formalization Note 3 (`main.tex:1959–1960`)**: Under the literal universal quantifier
`∀ (a, b) ∈ ℱ`, Fact 3(2) fails for a `𝒦_{1,c}` component with `s(K) = 10, opt(K) = 7` against
`ℱ = {(8, 5), (10, 7)}` (since `10 ≤ 8` is false), while the existential form `fracPreceqSet`
holds. -/
theorem nota10_universal_counterexample :
    ¬fracPreceqSetUniversal 10 7 ({(8, 5), (10, 7)} : Set (ℝ × ℝ)) ∧
    fracPreceqSet 10 7 ({(8, 5), (10, 7)} : Set (ℝ × ℝ)) := by
  refine ⟨fun h => ?_, ⟨(10, 7), Or.inr rfl, by norm_num [fracPreceq_iff]⟩⟩
  have h85 := h (8, 5) (Or.inl rfl)
  rw [fracPreceq_iff] at h85
  linarith

/-- **Notation 10(3) (`nota10`, `main.tex:1962`)**: `ℱ ⪯ (a, b)` iff `c / d ≤ a / b` for all
`(c, d) ∈ ℱ`. -/
def setPreceqFrac (ℱ : Set (ℝ × ℝ)) (a b : ℝ) : Prop :=
  ∀ p ∈ ℱ, p.1 / p.2 ≤ a / b

/-- Helper: every center component has `4 ≤ compS` (5-path has 4 matched vertices; edge/star has
2 matched vertices plus at least one satellite contributing 2). -/
theorem RescueState.four_le_compS [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) {Kc : HComp G} (hKc : st.IsCenter Kc) :
    4 ≤ st.compS Kc := by
  have hKcp := st.isCenter_iff.mp hKc
  cases Kc with
  | fivePath p =>
    rw [st.compS_fivePath hKc]; omega
  | edge e =>
    have hsat : ∃ S a w, st.satMap S = some (.edge e, a, w) :=
      hKcp.2.2.resolve_left (HComp.isBad_iff.mp (HComp.isBad_edge e))
    obtain ⟨S, a, w, hs⟩ := hsat
    have hpos : 1 ≤ (st.satsOf (.edge e)).ncard :=
      (Set.ncard_pos (st.finite_satsOf _)).mpr ⟨S, st.mem_satsOf_iff.mpr ⟨a, w, hs⟩⟩
    rw [RescueState.compS_eq, HComp.ncard_matchedVerts_of_isBad (HComp.isBad_edge e)]
    omega
  | star c mSat extraSats hne hcn hmn hcm hextra =>
    have hsat : ∃ S a w, st.satMap S = some (.star c mSat extraSats hne hcn hmn hcm hextra, a, w) :=
      hKcp.2.2.resolve_left
        (HComp.isBad_iff.mp (HComp.isBad_star c mSat extraSats hne hcn hmn hcm hextra))
    obtain ⟨S, a, w, hs⟩ := hsat
    have hpos : 1 ≤ (st.satsOf _).ncard :=
      (Set.ncard_pos (st.finite_satsOf _)).mpr ⟨S, st.mem_satsOf_iff.mpr ⟨a, w, hs⟩⟩
    rw [RescueState.compS_eq,
      HComp.ncard_matchedVerts_of_isBad (HComp.isBad_star c mSat extraSats hne hcn hmn hcm hextra)]
    omega
  | triangle v u z hnd h1 h2 h3 =>
    exact absurd (HComp.isTriangle_triangle v u z hnd h1 h2 h3) (st.lemma07.1 _ hKc)

/-- **Fact 3 (`fact03`, `main.tex:1970`)**: Complete six-part ratio classification of all components
`K ∈ 𝒦` partitioned by `|R ∩ V(K)| ∈ {0, 1, 2, 3, 4, 5}` and criticality. -/
theorem fact03 [Finite V] {G : SimpleGraph V} {res : Phase1Result G} (st : RescueState res) :
    (∀ Kc ∈ st.setKi 0,
      11 * st.compS Kc < 14 * st.effCompOpt Kc ∧
      (st.compS Kc : ℝ) / (st.effCompOpt Kc : ℝ) < 14 / 11) ∧
    (∀ Kc ∈ st.setKic 1,
      fracPreceqSet (st.compS Kc) (st.effCompOpt Kc) ({(8, 5), (10, 7)} : Set (ℝ × ℝ))) ∧
    (∀ Kc ∈ st.setKi 1 \ st.setKic 1,
      fracPreceqSet (st.compS Kc) (st.effCompOpt Kc)
        ({(6, 5), (8, 7), (10, 8), (12, 10), (14, 12), (16, 13)} : Set (ℝ × ℝ))) ∧
    (∀ Kc ∈ st.setKic 2,
      fracPreceqSet (st.compS Kc) (st.effCompOpt Kc)
        ({(16, 12), (18, 13), (14, 11)} : Set (ℝ × ℝ))) ∧
    (∀ Kc ∈ st.setKi 2 \ st.setKic 2,
      fracPreceqSet (st.compS Kc) (st.effCompOpt Kc)
        ({(6, 6), (12, 10), (14, 12), (16, 13), (18, 15)} : Set (ℝ × ℝ))) ∧
    (∀ Kc ∈ st.setKi 3,
      fracPreceqSet (st.compS Kc) (st.effCompOpt Kc)
        ({(18, 15), (20, 17), (12, 11)} : Set (ℝ × ℝ))) ∧
    (∀ Kc ∈ st.setKi 4, fracPreceq (st.compS Kc) (st.effCompOpt Kc) 22 20) ∧
    (∀ Kc ∈ st.setKi 5, fracPreceq (st.compS Kc) (st.effCompOpt Kc) 24 25) := by
  have hresp_of_pos : ∀ Kc, 0 < st.respAnchorCount Kc → st.IsResponsible Kc := by
    intro Kc hpos
    rw [RescueState.respAnchorCount_eq] at hpos
    obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
    exact st.isResponsible_iff.mpr ⟨v, hv⟩
  have hresp0_of_crit : ∀ {Kc}, st.IsCritical Kc → st.respAnchorCount Kc = 0 := by
    intro Kc hcr
    by_contra hne
    exact st.not_isCritical_and_isResponsible hcr (hresp_of_pos Kc (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: `𝒦₀`.
    intro Kc hK
    obtain ⟨hKc, hR0⟩ := st.mem_setKi_iff.mp hK
    have hsum := (st.compRCount_eq hKc).1
    have hnc : ¬st.IsCritical Kc :=
      fun h => (lemma10 st hKc (by omega)).2 (st.isCritical_iff.mp h).1
    have hlt := st.non_critical_ratio_lt hKc hnc
    have hs4 := st.four_le_compS hKc
    have hopt_pos : (0 : ℝ) < (st.effCompOpt Kc : ℝ) := by
      exact_mod_cast (show 0 < st.effCompOpt Kc by omega)
    refine ⟨hlt, ?_⟩
    rw [div_lt_div_iff₀ hopt_pos (by norm_num)]
    exact_mod_cast (show st.compS Kc * 11 < 14 * st.effCompOpt Kc by omega)
  · -- Part 2a: `𝒦_{1,c}`.
    intro Kc hK
    obtain ⟨hKi, hcr⟩ := st.mem_setKic_iff.mp hK
    obtain ⟨hKc, hR1⟩ := st.mem_setKi_iff.mp hKi
    have hsum := (st.compRCount_eq hKc).1
    have hr0 := hresp0_of_crit hcr
    have h2eq : st.twoAnchorCount Kc = 1 := by omega
    have hle := st.compOpt_le_effCompOpt Kc
    have hraw := (st.isCritical_iff.mp hcr).1
    cases Kc with
    | triangle v u z hnd h1 h2 h3 =>
      exact absurd (HComp.isTriangle_triangle v u z hnd h1 h2 h3) (st.lemma07.1 _ hKc)
    | star c mSat extraSats hne hcn hmn hcm hextra =>
      exact absurd hraw
        ((lemma13_edge_star st).2 c mSat extraSats hne hcn hmn hcm hextra hKc h2eq).2.2
    | edge e =>
      obtain ⟨hs8, hopt6, _⟩ := ((lemma13_edge_star st).1 e hKc h2eq).1 hraw
      exact ⟨(8, 5), Or.inl rfl,
        by dsimp only; exact_mod_cast (show 5 ≤ st.effCompOpt (.edge e) by omega),
        by dsimp only; exact_mod_cast (show st.compS (.edge e) ≤ 8 by omega)⟩
    | fivePath p =>
      have h13 := lemma13_fivePath st hKc h2eq
      have hs := st.compS_fivePath hKc
      by_cases hs12 : 12 ≤ st.compS (.fivePath p)
      · exact absurd hraw (h13.1 hs12).2
      · by_cases hs10 : st.compS (.fivePath p) = 10
        · obtain ⟨hopt7, _⟩ := (h13.2.1 hs10).1 hraw
          exact ⟨(10, 7), Or.inr rfl,
            by dsimp only; exact_mod_cast (show 7 ≤ st.effCompOpt (.fivePath p) by omega),
            by dsimp only; exact_mod_cast (show st.compS (.fivePath p) ≤ 10 by omega)⟩
        · have hs8 : st.compS (.fivePath p) = 8 := by have := h13.2.2.2; omega
          rcases (h13.2.2.1 hs8).1 hraw with ⟨hopt6, _⟩ | ⟨hopt5, _⟩
          · exact ⟨(8, 5), Or.inl rfl,
              by dsimp only; exact_mod_cast (show 5 ≤ st.effCompOpt (.fivePath p) by omega),
              by dsimp only; exact_mod_cast (show st.compS (.fivePath p) ≤ 8 by omega)⟩
          · exact ⟨(8, 5), Or.inl rfl,
              by dsimp only; exact_mod_cast (show 5 ≤ st.effCompOpt (.fivePath p) by omega),
              by dsimp only; exact_mod_cast (show st.compS (.fivePath p) ≤ 8 by omega)⟩
  · -- Part 2b: `𝒦₁ \ 𝒦_{1,c}`.
    intro Kc ⟨hKi, hnotKic⟩
    obtain ⟨hKc, hR1⟩ := st.mem_setKi_iff.mp hKi
    have hnc : ¬st.IsCritical Kc := fun h => hnotKic (st.mem_setKic_iff.mpr ⟨hKi, h⟩)
    have hlt := st.non_critical_ratio_lt hKc hnc
    have hsum := (st.compRCount_eq hKc).1
    have hcases_s : st.compS Kc = 6 ∨ st.compS Kc = 8 ∨ st.compS Kc = 10 ∨
        st.compS Kc = 12 ∨ st.compS Kc = 14 ∨ st.compS Kc = 16 := by
      by_cases h2 : st.twoAnchorCount Kc = 1
      · cases Kc with
        | triangle v u z hnd h1 h2' h3 =>
          exact absurd (HComp.isTriangle_triangle v u z hnd h1 h2' h3) (st.lemma07.1 _ hKc)
        | star c mSat extraSats hne hcn hmn hcm hextra =>
          exact Or.inl ((lemma13_edge_star st).2 c mSat extraSats hne hcn hmn hcm hextra hKc h2).1
        | edge e =>
          by_cases hr : st.IsRawCritical (.edge e)
          · exact Or.inr (Or.inl (((lemma13_edge_star st).1 e hKc h2).1 hr).1)
          · rcases ((lemma13_edge_star st).1 e hKc h2).2 hr with ⟨h6, _⟩ | ⟨h8, _⟩
            · exact Or.inl h6
            · exact Or.inr (Or.inl h8)
        | fivePath p =>
          have hs := st.compS_fivePath hKc
          have hrng := (lemma13_fivePath st hKc h2).2.2.2
          omega
      · have hr1 : st.respAnchorCount Kc = 1 := by omega
        have hresp := hresp_of_pos Kc (by omega)
        have hstr := st.responsible_structure hKc hresp
        cases Kc with
        | triangle v u z hnd h1 h2' h3 =>
          exact absurd (HComp.isTriangle_triangle v u z hnd h1 h2' h3) (st.lemma07.1 _ hKc)
        | star c mSat extraSats hne hcn hmn hcm hextra =>
          exact absurd rfl (hstr.2.2.2.2 c mSat extraSats hne hcn hmn hcm hextra)
        | edge e => exact Or.inl (hstr.2.2.1 e rfl).2.1
        | fivePath p =>
          rcases (hstr.2.2.2.1 p rfl).1 (by omega) with ⟨_, h6 | h8⟩
          · exact Or.inl h6
          · exact Or.inr (Or.inl h8)
    rcases hcases_s with hs | hs | hs | hs | hs | hs
    · exact ⟨(6, 5), Or.inl rfl,
        by dsimp only; exact_mod_cast (show 5 ≤ st.effCompOpt Kc by omega),
        by dsimp only; exact_mod_cast (show st.compS Kc ≤ 6 by omega)⟩
    · exact ⟨(8, 7), Or.inr (Or.inl rfl),
        by dsimp only; exact_mod_cast (show 7 ≤ st.effCompOpt Kc by omega),
        by dsimp only; exact_mod_cast (show st.compS Kc ≤ 8 by omega)⟩
    · exact ⟨(10, 8), Or.inr (Or.inr (Or.inl rfl)),
        by dsimp only; exact_mod_cast (show 8 ≤ st.effCompOpt Kc by omega),
        by dsimp only; exact_mod_cast (show st.compS Kc ≤ 10 by omega)⟩
    · exact ⟨(12, 10), Or.inr (Or.inr (Or.inr (Or.inl rfl))),
        by dsimp only; exact_mod_cast (show 10 ≤ st.effCompOpt Kc by omega),
        by dsimp only; exact_mod_cast (show st.compS Kc ≤ 12 by omega)⟩
    · exact ⟨(14, 12), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        by dsimp only; exact_mod_cast (show 12 ≤ st.effCompOpt Kc by omega),
        by dsimp only; exact_mod_cast (show st.compS Kc ≤ 14 by omega)⟩
    · exact ⟨(16, 13), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
        by dsimp only; exact_mod_cast (show 13 ≤ st.effCompOpt Kc by omega),
        by dsimp only; exact_mod_cast (show st.compS Kc ≤ 16 by omega)⟩
  · -- Part 3a: `𝒦_{2,c}`.
    intro Kc hK
    obtain ⟨hKi, hcr⟩ := st.mem_setKic_iff.mp hK
    obtain ⟨hKc, hR2⟩ := st.mem_setKi_iff.mp hKi
    have hsum := (st.compRCount_eq hKc).1
    have hr0 := hresp0_of_crit hcr
    have h2eq : st.twoAnchorCount Kc = 2 := by omega
    have hle := st.compOpt_le_effCompOpt Kc
    have hraw := (st.isCritical_iff.mp hcr).1
    cases Kc with
    | triangle v u z hnd h1 h2 h3 =>
      exact absurd (HComp.isTriangle_triangle v u z hnd h1 h2 h3) (st.lemma07.1 _ hKc)
    | star c mSat extraSats hne hcn hmn hcm hextra =>
      rw [st.twoAnchorCount_star] at h2eq; split_ifs at h2eq; omega
    | edge e => exact absurd hraw (lemma12_edge st hKc h2eq).2.2
    | fivePath p =>
      have h12 := lemma12_fivePath st hKc h2eq
      have hs := st.compS_fivePath hKc
      have hrng := h12.2.2.2.2
      have hcases : st.compS (.fivePath p) = 18 ∨ st.compS (.fivePath p) = 16 ∨
          st.compS (.fivePath p) = 14 := by
        by_contra h
        exact (h12.1 (by omega)).2 hraw
      rcases hcases with hs18 | hs16 | hs14
      · obtain ⟨hopt, _⟩ := (h12.2.1 hs18).1 hraw
        exact ⟨(18, 13), Or.inr (Or.inl rfl),
          by dsimp only; exact_mod_cast
            (show 13 ≤ st.effCompOpt (.fivePath p) by rcases hopt with h | h <;> omega),
          by dsimp only; exact_mod_cast (show st.compS (.fivePath p) ≤ 18 by omega)⟩
      · obtain ⟨hopt, _⟩ := (h12.2.2.1 hs16).1 hraw
        exact ⟨(16, 12), Or.inl rfl,
          by dsimp only; exact_mod_cast (show 12 ≤ st.effCompOpt (.fivePath p) by omega),
          by dsimp only; exact_mod_cast (show st.compS (.fivePath p) ≤ 16 by omega)⟩
      · obtain ⟨hopt, _⟩ := (h12.2.2.2.1 hs14).1 hraw
        exact ⟨(14, 11), Or.inr (Or.inr rfl),
          by dsimp only; exact_mod_cast (show 11 ≤ st.effCompOpt (.fivePath p) by omega),
          by dsimp only; exact_mod_cast (show st.compS (.fivePath p) ≤ 14 by omega)⟩
  · -- Part 3b: `𝒦₂ \ 𝒦_{2,c}`.
    intro Kc ⟨hKi, hnotKic⟩
    obtain ⟨hKc, hR2⟩ := st.mem_setKi_iff.mp hKi
    have hnc : ¬st.IsCritical Kc := fun h => hnotKic (st.mem_setKic_iff.mpr ⟨hKi, h⟩)
    have hlt := st.non_critical_ratio_lt hKc hnc
    have hsum := (st.compRCount_eq hKc).1
    by_cases htwo2 : st.twoAnchorCount Kc = 2
    · cases Kc with
      | triangle v u z hnd h1 h2 h3 =>
        exact absurd (HComp.isTriangle_triangle v u z hnd h1 h2 h3) (st.lemma07.1 _ hKc)
      | star c mSat extraSats hne hcn hmn hcm hextra =>
        rw [st.twoAnchorCount_star] at htwo2; split_ifs at htwo2; omega
      | edge e =>
        obtain ⟨hs10, hopt10, _⟩ := lemma12_edge st hKc htwo2
        have hle := st.compOpt_le_effCompOpt (.edge e)
        exact ⟨(12, 10), Or.inr (Or.inl rfl),
          by dsimp only; exact_mod_cast (show 10 ≤ st.effCompOpt (.edge e) by omega),
          by dsimp only; exact_mod_cast (show st.compS (.edge e) ≤ 12 by omega)⟩
      | fivePath p =>
        have hs := st.compS_fivePath hKc
        have hrng := (lemma12_fivePath st hKc htwo2).2.2.2.2
        have h2c := st.twoAnchorCount_fivePath p; rw [htwo2] at h2c
        have hge2 : ∀ d : ℕ, 2 * (if d = 2 then 1 else 0) ≤ d := fun d => by split_ifs <;> omega
        have h12_le : 12 ≤ st.compS (.fivePath p) := by
          have := hge2 (st.anchorDeg (.fivePath p) p.v₁)
          have := hge2 (st.anchorDeg (.fivePath p) p.v₂)
          have := hge2 (st.anchorDeg (.fivePath p) p.v₃)
          have := hge2 (st.anchorDeg (.fivePath p) p.v₄)
          have := hge2 (st.anchorDeg (.fivePath p) p.v₅)
          omega
        have hcases : st.compS (.fivePath p) = 12 ∨ st.compS (.fivePath p) = 14 ∨
            st.compS (.fivePath p) = 16 ∨ st.compS (.fivePath p) = 18 := by omega
        rcases hcases with hs' | hs' | hs' | hs'
        · exact ⟨(12, 10), Or.inr (Or.inl rfl),
            by dsimp only; exact_mod_cast (show 10 ≤ st.effCompOpt (.fivePath p) by omega),
            by dsimp only; exact_mod_cast (show st.compS (.fivePath p) ≤ 12 by omega)⟩
        · exact ⟨(14, 12), Or.inr (Or.inr (Or.inl rfl)),
            by dsimp only; exact_mod_cast (show 12 ≤ st.effCompOpt (.fivePath p) by omega),
            by dsimp only; exact_mod_cast (show st.compS (.fivePath p) ≤ 14 by omega)⟩
        · exact ⟨(16, 13), Or.inr (Or.inr (Or.inr (Or.inl rfl))),
            by dsimp only; exact_mod_cast (show 13 ≤ st.effCompOpt (.fivePath p) by omega),
            by dsimp only; exact_mod_cast (show st.compS (.fivePath p) ≤ 16 by omega)⟩
        · exact ⟨(18, 15), Or.inr (Or.inr (Or.inr (Or.inr rfl))),
            by dsimp only; exact_mod_cast (show 15 ≤ st.effCompOpt (.fivePath p) by omega),
            by dsimp only; exact_mod_cast (show st.compS (.fivePath p) ≤ 18 by omega)⟩
    · -- `twoAnchorCount ≤ 1` and `respAnchorCount ≥ 1`: responsible component!
      have hresp := hresp_of_pos Kc (by omega)
      have hstr := st.responsible_structure hKc hresp
      cases Kc with
      | triangle v u z hnd h1 h2 h3 =>
        exact absurd (HComp.isTriangle_triangle v u z hnd h1 h2 h3) (st.lemma07.1 _ hKc)
      | star c mSat extraSats hne hcn hmn hcm hextra =>
        exact absurd rfl (hstr.2.2.2.2 c mSat extraSats hne hcn hmn hcm hextra)
      | edge e =>
        obtain ⟨_, hs6, hopt6, _, _⟩ := hstr.2.2.1 e rfl
        exact ⟨(6, 6), Or.inl rfl, by dsimp only; exact_mod_cast hopt6,
          by dsimp only; exact_mod_cast (show st.compS (.edge e) ≤ 6 by omega)⟩
      | fivePath p =>
        by_cases h0 : st.twoAnchorCount (.fivePath p) = 0
        · have := ((hstr.2.2.2.1 p rfl).1 h0).1; omega
        · have h1 : st.twoAnchorCount (.fivePath p) = 1 := by omega
          rcases (hstr.2.2.2.1 p rfl).2 h1 with ⟨_, ⟨hs12, ho⟩ | ⟨hs14, ho⟩ | ⟨hs16, ho⟩⟩ | ⟨h2, _⟩
          · exact ⟨(12, 10), Or.inr (Or.inl rfl), by dsimp only; exact_mod_cast ho,
              by dsimp only; exact_mod_cast (show st.compS (.fivePath p) ≤ 12 by omega)⟩
          · exact ⟨(14, 12), Or.inr (Or.inr (Or.inl rfl)), by dsimp only; exact_mod_cast ho,
              by dsimp only; exact_mod_cast (show st.compS (.fivePath p) ≤ 14 by omega)⟩
          · exact ⟨(16, 13), Or.inr (Or.inr (Or.inr (Or.inl rfl))),
              by dsimp only; exact_mod_cast ho,
              by dsimp only; exact_mod_cast (show st.compS (.fivePath p) ≤ 16 by omega)⟩
          · omega
  · -- Part 4: `𝒦₃`.
    intro Kc hK
    obtain ⟨hKc, hR3⟩ := st.mem_setKi_iff.mp hK
    have hsum := (st.compRCount_eq hKc).1
    have hle := st.compOpt_le_effCompOpt Kc
    by_cases htwo3 : 3 ≤ st.twoAnchorCount Kc
    · have hr0 := st.respAnchorCount_eq_zero_of_two_le (Kc := Kc) (by omega)
      have h3 : st.twoAnchorCount Kc = 3 := by omega
      rcases (lemma11 st hKc htwo3).2.2.2.1 h3 with ⟨hs20, ho17⟩ | ⟨hs18, ho15⟩
      · exact ⟨(20, 17), Or.inr (Or.inl rfl),
          by dsimp only; exact_mod_cast (show 17 ≤ st.effCompOpt Kc by omega),
          by dsimp only; exact_mod_cast (show st.compS Kc ≤ 20 by omega)⟩
      · exact ⟨(18, 15), Or.inl rfl,
          by dsimp only; exact_mod_cast (show 15 ≤ st.effCompOpt Kc by omega),
          by dsimp only; exact_mod_cast (show st.compS Kc ≤ 18 by omega)⟩
    · have htwo_le1 : st.twoAnchorCount Kc ≤ 1 := by
        by_contra hgt
        have hr0 := st.respAnchorCount_eq_zero_of_two_le (Kc := Kc) (by omega)
        omega
      have hresp := hresp_of_pos Kc (by omega)
      have hstr := st.responsible_structure hKc hresp
      cases Kc with
      | triangle v u z hnd h1 h2 h3 =>
        exact absurd (HComp.isTriangle_triangle v u z hnd h1 h2 h3) (st.lemma07.1 _ hKc)
      | star c mSat extraSats hne hcn hmn hcm hextra =>
        exact absurd rfl (hstr.2.2.2.2 c mSat extraSats hne hcn hmn hcm hextra)
      | edge e =>
        have := hstr.2.2.1 e rfl; omega
      | fivePath p =>
        by_cases h0 : st.twoAnchorCount (.fivePath p) = 0
        · have := ((hstr.2.2.2.1 p rfl).1 h0).1; omega
        · have h1 : st.twoAnchorCount (.fivePath p) = 1 := by omega
          rcases (hstr.2.2.2.1 p rfl).2 h1 with ⟨hrc1, _⟩ | ⟨_, hs12, ho11⟩
          · omega
          · exact ⟨(12, 11), Or.inr (Or.inr rfl), by dsimp only; exact_mod_cast ho11,
              by dsimp only; exact_mod_cast (show st.compS (.fivePath p) ≤ 12 by omega)⟩
  · -- Part 5: `𝒦₄`.
    intro Kc hK
    obtain ⟨hKc, hR4⟩ := st.mem_setKi_iff.mp hK
    have hsum := (st.compRCount_eq hKc).1
    have htwo4 : st.twoAnchorCount Kc = 4 := by
      by_cases h2 : 2 ≤ st.twoAnchorCount Kc
      · have hr0 := st.respAnchorCount_eq_zero_of_two_le h2; omega
      · exfalso
        have hresp := hresp_of_pos Kc (by omega)
        have hstr := st.responsible_structure hKc hresp
        cases Kc with
        | triangle v u z hnd h1 h2' h3 =>
          exact absurd (HComp.isTriangle_triangle v u z hnd h1 h2' h3) (st.lemma07.1 _ hKc)
        | star c mSat extraSats hne hcn hmn hcm hextra =>
          exact hstr.2.2.2.2 c mSat extraSats hne hcn hmn hcm hextra rfl
        | edge e => have := hstr.2.2.1 e rfl; omega
        | fivePath p =>
          by_cases h0 : st.twoAnchorCount (.fivePath p) = 0
          · have := ((hstr.2.2.2.1 p rfl).1 h0).1; omega
          · rcases (hstr.2.2.2.1 p rfl).2 (by omega) with ⟨h1, _⟩ | ⟨h2', _⟩ <;> omega
    obtain ⟨hs22, ho20⟩ := (lemma11 st hKc (by omega)).2.2.1 htwo4
    have hle := st.compOpt_le_effCompOpt Kc
    exact ⟨by exact_mod_cast (show 20 ≤ st.effCompOpt Kc by omega),
      by exact_mod_cast (show st.compS Kc ≤ 22 by omega)⟩
  · -- Part 6: `𝒦₅`.
    intro Kc hK
    obtain ⟨hKc, hR5⟩ := st.mem_setKi_iff.mp hK
    have hsum := (st.compRCount_eq hKc).1
    have htwo5 : st.twoAnchorCount Kc = 5 := by
      by_cases h2 : 2 ≤ st.twoAnchorCount Kc
      · have hr0 := st.respAnchorCount_eq_zero_of_two_le h2; omega
      · exfalso
        have hresp := hresp_of_pos Kc (by omega)
        have hstr := st.responsible_structure hKc hresp
        cases Kc with
        | triangle v u z hnd h1 h2' h3 =>
          exact absurd (HComp.isTriangle_triangle v u z hnd h1 h2' h3) (st.lemma07.1 _ hKc)
        | star c mSat extraSats hne hcn hmn hcm hextra =>
          exact hstr.2.2.2.2 c mSat extraSats hne hcn hmn hcm hextra rfl
        | edge e => have := hstr.2.2.1 e rfl; omega
        | fivePath p =>
          by_cases h0 : st.twoAnchorCount (.fivePath p) = 0
          · have := ((hstr.2.2.2.1 p rfl).1 h0).1; omega
          · rcases (hstr.2.2.2.1 p rfl).2 (by omega) with ⟨h1, _⟩ | ⟨h2', _⟩ <;> omega
    obtain ⟨hs24, ho25⟩ := (lemma11 st hKc (by omega)).2.1 htwo5
    have hle := st.compOpt_le_effCompOpt Kc
    exact ⟨by exact_mod_cast (show 25 ≤ st.effCompOpt Kc by omega),
      by exact_mod_cast (show st.compS Kc ≤ 24 by omega)⟩

end Notation10AndFact03

section Lemmas18And19

variable {V : Type*}

/-- Finiteness of `st.setK`. -/
theorem RescueState.finite_setK {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) : st.setK.Finite :=
  (List.finite_toSet res.comps).subset fun _ h => (st.isCenter_iff.mp (st.mem_setK_iff.mp h)).1

/-- Step 4 packing order lower bound: `∑_{K ∈ 𝒦} effCompOpt(K)`. -/
noncomputable def RescueState.step4Alg {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) : ℕ :=
  ∑ Kc ∈ st.finite_setK.toFinset, st.effCompOpt Kc

/-- Step 4 produces a genuine feasible packing of `G` with order at least `st.step4Alg`
(`main.tex:1916–1919`). -/
theorem RescueState.exists_step4_packing [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) :
    ∃ ℱ : Set G.Subgraph, IsFeasiblePacking G ℱ ∧ st.step4Alg ≤ packingOrder ℱ := by
  classical
  let sK : Finset (HComp G) := st.finite_setK.toFinset
  have hex : ∀ Kc : HComp G, Kc ∈ sK → ∃ 𝒢 : Set G.Subgraph,
      IsFeasiblePacking G 𝒢 ∧ packingVertices 𝒢 ⊆ st.compVerts Kc ∧
      st.effCompOpt Kc ≤ packingOrder 𝒢 := fun Kc _ => by
    obtain ⟨ℱ₀, hℱ₀, hord₀⟩ := exists_opt_packing (G.induce (st.compVerts Kc))
    obtain ⟨𝒢, h𝒢, hGv, hGord⟩ := hℱ₀.map_induce
    refine ⟨𝒢, h𝒢, ?_, ?_⟩
    · intro x hx; rw [hGv] at hx; obtain ⟨y, _, rfl⟩ := hx; exact y.2
    · rw [hGord, hord₀]; exact st.effCompOpt_le_induce Kc
  -- Combine by induction over `t ⊆ sK`.
  have hbuild : ∀ t : Finset (HComp G), t ⊆ sK →
      ∃ ℱ : Set G.Subgraph, IsFeasiblePacking G ℱ ∧
        packingVertices ℱ ⊆ ⋃ Kc ∈ t, st.compVerts Kc ∧
        ∑ Kc ∈ t, st.effCompOpt Kc ≤ packingOrder ℱ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨∅, isFeasiblePacking_empty G,
        fun _ hx => by obtain ⟨_, hP, _⟩ := mem_packingVertices_iff.mp hx; exact hP.elim,
        by simp⟩
    | @insert Kc t hnot ih =>
      intro hsub
      have hKc_in : Kc ∈ sK := hsub (Finset.mem_insert_self Kc t)
      obtain ⟨𝒢, h𝒢, hGv, hGord⟩ := hex Kc hKc_in
      obtain ⟨ℱ, hℱ, hFv, hFord⟩ := ih (Finset.Subset.trans (Finset.subset_insert Kc t) hsub)
      have hdisj : Disjoint (packingVertices 𝒢) (packingVertices ℱ) := by
        refine Disjoint.mono hGv hFv ?_
        rw [Set.disjoint_iUnion₂_right]
        intro Kc' hKc't
        have hne : Kc ≠ Kc' := fun h => hnot (h ▸ hKc't)
        exact st.disjoint_compVerts (st.mem_setK_iff.mp (st.finite_setK.mem_toFinset.mp hKc_in))
          (st.mem_setK_iff.mp
            (st.finite_setK.mem_toFinset.mp (hsub (Finset.mem_insert_of_mem hKc't)))) hne
      refine ⟨𝒢 ∪ ℱ, h𝒢.union hℱ hdisj, ?_, ?_⟩
      · intro x hx
        rw [Finset.set_biUnion_insert]
        rcases mem_packingVertices_iff.mp hx with ⟨P, hP | hP, hxP⟩
        · exact Or.inl (hGv (mem_packingVertices_iff.mpr ⟨P, hP, hxP⟩))
        · exact Or.inr (hFv (mem_packingVertices_iff.mpr ⟨P, hP, hxP⟩))
      · rw [packingOrder_union_of_disjoint hdisj, Finset.sum_insert hnot]
        omega
  obtain ⟨ℱ, hℱ, _, hord⟩ := hbuild sK (Finset.Subset.refl sK)
  exact ⟨ℱ, hℱ, hord⟩

/-- **Lemma 18 (non-strict bound, `main.tex:2027`)**: If no component of `H + C` is critical, then
`22 * opt(G) ≤ 35 * step4Alg(st)`, i.e. `opt(G) ≤ (35 / 22) * step4Alg(st)`. -/
theorem lemma18_le [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (hnc : ∀ Kc, ¬st.IsCritical Kc) :
    22 * opt G ≤ 35 * st.step4Alg ∧ (opt G : ℝ) ≤ (35 / 22 : ℝ) * (st.step4Alg : ℝ) := by
  classical
  have h5 := st.four_mul_opt_le
  have hsumS : ∑ Kc ∈ st.finite_setK.toFinset, st.compS Kc =
      (matchedVertsMC res st.rescueGraph).ncard := by
    have hfin_eq : st.finite_setK.toFinset =
        ((List.finite_toSet res.comps).subset fun _ h => (st.isCenter_iff.mp h).1 :
          {Kc : HComp G | st.IsCenter Kc}.Finite).toFinset := by
      ext Kc; simp [st.mem_setK_iff]
    rw [hfin_eq]; exact st.sum_compS_eq_matchedVertsMC
  have hsum_le : 11 * (matchedVertsMC res st.rescueGraph).ncard ≤ 14 * st.step4Alg := by
    rw [← hsumS, RescueState.step4Alg, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun Kc hKc => ?_
    exact (st.non_critical_ratio_lt
      (st.mem_setK_iff.mp (st.finite_setK.mem_toFinset.mp hKc)) (hnc Kc)).le
  have hnat : 22 * opt G ≤ 35 * st.step4Alg := by omega
  refine ⟨hnat, ?_⟩
  have hr : (22 : ℝ) * (opt G : ℝ) ≤ 35 * (st.step4Alg : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Lemma 18 (strict bound for `0 < opt(G)`, `main.tex:2027`)**: Under the non-degeneracy
condition `0 < opt(G)`, if no component of `H + C` is critical, then
`opt(G) < (35 / 22) * step4Alg(st)`. -/
theorem lemma18_strict_of_opt_pos [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (hnc : ∀ Kc, ¬st.IsCritical Kc) (hpos : 0 < opt G) :
    (opt G : ℝ) < (35 / 22 : ℝ) * (st.step4Alg : ℝ) := by
  classical
  have h5 := st.four_mul_opt_le
  have hsumS : ∑ Kc ∈ st.finite_setK.toFinset, st.compS Kc =
      (matchedVertsMC res st.rescueGraph).ncard := by
    have hfin_eq : st.finite_setK.toFinset =
        ((List.finite_toSet res.comps).subset fun _ h => (st.isCenter_iff.mp h).1 :
          {Kc : HComp G | st.IsCenter Kc}.Finite).toFinset := by
      ext Kc; simp [st.mem_setK_iff]
    rw [hfin_eq]; exact st.sum_compS_eq_matchedVertsMC
  have hne : st.finite_setK.toFinset.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsumS
    omega
  have hsum_lt : 11 * (matchedVertsMC res st.rescueGraph).ncard < 14 * st.step4Alg := by
    rw [← hsumS, RescueState.step4Alg, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty hne fun Kc hKc =>
      st.non_critical_ratio_lt (st.mem_setK_iff.mp (st.finite_setK.mem_toFinset.mp hKc)) (hnc Kc)
  have hnat : 22 * opt G < 35 * st.step4Alg := by omega
  have hr : (22 : ℝ) * (opt G : ℝ) < 35 * (st.step4Alg : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Formalization Note 2 (`main.tex:2027–2031`)**: The strict inequality
`opt(G) < (35 / 22) * alg(G)` in Lemma 18 fails when `opt(G) = 0`, even on a 5-vertex graph
(`|V(G)| = 5 > 4`, bypassing Step 0): on `K₃ ⊔ K₂` on `Fin 5`, there are no critical components,
`opt(G) = 0`, `step4Alg = 0`, and `¬((opt G : ℝ) < (35 / 22) * (step4Alg : ℝ))`. -/
theorem lemma18_zero_counterexample :
    ∃ (G : SimpleGraph (Fin 5)) (res : Phase1Result G) (st : RescueState res),
      (∀ Kc, ¬st.IsCritical Kc) ∧ opt G = 0 ∧ st.step4Alg = 0 ∧
      ¬((opt G : ℝ) < (35 / 22 : ℝ) * (st.step4Alg : ℝ)) := by
  let G : SimpleGraph (Fin 5) := {
    Adj x y := (x ≠ y) ∧ ((x.1 < 3 ∧ y.1 < 3) ∨ (3 ≤ x.1 ∧ 3 ≤ y.1))
    symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
      rcases h with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨b, a⟩
      · exact Or.inr ⟨b, a⟩⟩⟩
    loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩
  }
  have hopt0 : opt G = 0 := by
    obtain ⟨ℱ, hℱ, hord⟩ := exists_opt_packing G
    rw [← hord]
    have hempty : ℱ = ∅ := by
      ext P; simp only [Set.mem_empty_iff_false, iff_false]
      intro hP
      obtain ⟨u, v, w, hw, hlen, rfl⟩ := isGeKPath_iff.mp ((isFeasiblePacking_iff.mp hℱ).1 P hP)
      have hvp := IsVertexPath.of_walk_isPath hw
      have hlp := isVertexPath_iff.mp hvp
      have h4 : 4 ≤ w.support.length := by rw [Walk.length_support]; exact hlen
      have hsame : ∀ i (hi : i < w.support.length),
          (w.support[i].1 < 3 ↔ (w.support[0]'(by omega)).1 < 3) := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          have hadj := List.isChain_iff_getElem.mp hlp.2.1 k (by omega)
          have hstep : w.support[k + 1].1 < 3 ↔ (w.support[k]'(by omega)).1 < 3 := by
            rcases hadj.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
          exact hstep.trans (ih (by omega))
      -- All 4 distinct vertices `w.support[0..3]` lie in either `{0,1,2}` (size 3) or `{3,4}` (size
      -- 2)!
      have h01 : w.support[0]'(by omega) ≠ w.support[1]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hlp.1).mp h; omega
      have h02 : w.support[0]'(by omega) ≠ w.support[2]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hlp.1).mp h; omega
      have h03 : w.support[0]'(by omega) ≠ w.support[3]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hlp.1).mp h; omega
      have h12 : w.support[1]'(by omega) ≠ w.support[2]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hlp.1).mp h; omega
      have h13 : w.support[1]'(by omega) ≠ w.support[3]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hlp.1).mp h; omega
      have h23 : w.support[2]'(by omega) ≠ w.support[3]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hlp.1).mp h; omega
      have s1 := hsame 1 (by omega); have s2 := hsame 2 (by omega); have s3 := hsame 3 (by omega)
      have hv0 := (w.support[0]'(by omega)).2; have hv1 := (w.support[1]'(by omega)).2
      have hv2 := (w.support[2]'(by omega)).2; have hv3 := (w.support[3]'(by omega)).2
      have n01 : (w.support[0]'(by omega)).1 ≠ (w.support[1]'(by omega)).1 :=
        fun h => h01 (Fin.ext h)
      have n02 : (w.support[0]'(by omega)).1 ≠ (w.support[2]'(by omega)).1 :=
        fun h => h02 (Fin.ext h)
      have n03 : (w.support[0]'(by omega)).1 ≠ (w.support[3]'(by omega)).1 :=
        fun h => h03 (Fin.ext h)
      have n12 : (w.support[1]'(by omega)).1 ≠ (w.support[2]'(by omega)).1 :=
        fun h => h12 (Fin.ext h)
      have n13 : (w.support[1]'(by omega)).1 ≠ (w.support[3]'(by omega)).1 :=
        fun h => h13 (Fin.ext h)
      have n23 : (w.support[2]'(by omega)).1 ≠ (w.support[3]'(by omega)).1 :=
        fun h => h23 (Fin.ext h)
      omega
    rw [hempty]; simp
  obtain ⟨res⟩ := exists_phase1Result G
  obtain ⟨st⟩ := RescueState.exists res
  have hstep0 : st.step4Alg = 0 := by
    obtain ⟨ℱ, hℱ, hord⟩ := st.exists_step4_packing
    have hle := hℱ.packingOrder_le_opt
    omega
  have hnc : ∀ Kc, ¬st.IsCritical Kc := by
    intro Kc hcr
    have hraw := (st.isCritical_iff.mp hcr).1
    have hKc := (st.isRawCritical_iff.mp hraw).1
    have hge5 : 5 ≤ st.effCompOpt Kc := by
      obtain ⟨a, _, ha2⟩ := (st.rawCritical_structure hraw).2.1
      obtain ⟨l, hlvp, hllen, _⟩ := st.exists_anchorP hKc ha2
      have hge := opt_ge_sum_of_disjoint_vertexPaths [l]
        (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact ⟨hlvp, by omega⟩)
        (by simp)
      rw [← RescueState.compOpt_eq] at hge
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hge
      exact le_trans (by omega) (st.compOpt_le_effCompOpt Kc)
    have hle : st.effCompOpt Kc ≤ st.step4Alg :=
      Finset.single_le_sum (f := st.effCompOpt) (fun _ _ => Nat.zero_le _)
        (st.finite_setK.mem_toFinset.mpr (st.mem_setK_iff.mpr hKc))
    omega
  exact ⟨G, res, st, hnc, hopt0, hstep0, by simp [hopt0, hstep0]⟩

/-- Lower bound `1.87 < approxRatio`. -/
private theorem approxRatio_gt_187 : (187 / 100 : ℝ) < approxRatio := by
  have hsq := approxRatio_sq_eq
  have hpos := approxRatio_pos
  nlinarith

/-- **Lemma 19 (`lemma19`, `main.tex:2040`)**: If at least one component of `H + C` is critical and
`(∑_{i=1}^5 i * |𝒦_i|) / (|𝒦_{1,c}| + 2 * |𝒦_{2,c}|) > (5 / 7) * approxRatio`, then
`opt(G) ≤ approxRatio * step4Alg(st)`. -/
theorem lemma19 [Finite V] {G : SimpleGraph V} {res : Phase1Result G}
    (st : RescueState res) (hcrit : ∃ Kc, st.IsCritical Kc)
    (hratio : (5 / 7 : ℝ) * approxRatio <
      ((∑ i ∈ Finset.Icc 1 5, i * (st.setKi i).ncard : ℕ) : ℝ) /
        (((st.setKic 1).ncard + 2 * (st.setKic 2).ncard : ℕ) : ℝ)) :
    (opt G : ℝ) ≤ approxRatio * (st.step4Alg : ℝ) := by
  classical
  have hden_pos : (0 : ℝ) < (((st.setKic 1).ncard + 2 * (st.setKic 2).ncard : ℕ) : ℝ) := by
    obtain ⟨Kc₀, hKc₀⟩ := hcrit
    obtain ⟨a, ha_anc, ha2⟩ := (st.rawCritical_structure (st.isCritical_iff.mp hKc₀).1).2.1
    have hne : st.setRc.Nonempty :=
      ⟨a, st.mem_setRc_iff.mpr ⟨Kc₀, st.isCriticalAnchor_iff.mpr ⟨hKc₀, ha_anc, ha2⟩⟩⟩
    have hpos : 0 < st.setRc.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
    rw [st.ncard_setRc_eq] at hpos
    exact_mod_cast hpos
  have hratio_mul : (5 / 7 : ℝ) * approxRatio *
      (((st.setKic 1).ncard + 2 * (st.setKic 2).ncard : ℕ) : ℝ) <
      ((∑ i ∈ Finset.Icc 1 5, i * (st.setKi i).ncard : ℕ) : ℝ) :=
    (lt_div_iff₀ hden_pos).mp hratio
  let r : ℝ := approxRatio
  have hr_gt : (187 / 100 : ℝ) < r := approxRatio_gt_187
  have hr_lt : r < (15 / 8 : ℝ) := approxRatio_lt_fifteen_div_eight
  have h4r6_pos : 0 < 4 * r - 6 := four_mul_approxRatio_sub_six_pos
  have hcharge_id : (4 * r - 6) * (5 * r - 7) / 7 = 8 - 4 * r := charging_identity
  let sK : Finset (HComp G) := st.finite_setK.toFinset
  -- Define the charged score `s'(K)` for each `K ∈ 𝒦` (`main.tex:2079–2081`).
  let sPrime : HComp G → ℝ := fun Kc =>
    if st.IsCritical Kc then (st.compS Kc : ℝ) - (8 - 4 * r) * (st.compRCount Kc : ℝ)
    else (st.compS Kc : ℝ) + (4 * r - 6) * (st.compRCount Kc : ℝ)
  -- Step A: `|V(M_C)| ≤ ∑_{K ∈ 𝒦} s'(K)` (Equation 42, `main.tex:2060–2077`).
  have hsumS : (∑ Kc ∈ sK, (st.compS Kc : ℝ)) =
    ((matchedVertsMC res st.rescueGraph).ncard : ℝ) := by
    have hfin_eq : sK =
        ((List.finite_toSet res.comps).subset fun _ h => (st.isCenter_iff.mp h).1 :
          {Kc : HComp G | st.IsCenter Kc}.Finite).toFinset := by
      ext Kc; simp [sK, st.mem_setK_iff]
    have h' : (∑ Kc ∈ sK, st.compS Kc) = (matchedVertsMC res st.rescueGraph).ncard := by
      rw [hfin_eq]; exact st.sum_compS_eq_matchedVertsMC
    exact_mod_cast h'
  have hsumR : (∑ Kc ∈ sK, (st.compRCount Kc : ℝ)) =
      ((∑ i ∈ Finset.Icc 1 5, i * (st.setKi i).ncard : ℕ) : ℝ) := by
    have hR := st.ncard_setR_eq_sum
    have hpart : st.setR = ⋃ Kc ∈ sK, (st.setR ∩ st.compVerts Kc) := by
      ext v; simp only [Set.mem_iUnion, Set.mem_inter_iff, sK, st.finite_setK.mem_toFinset,
        st.mem_setK_iff, exists_prop]
      constructor
      · intro hv
        obtain ⟨Kc, hKc, hv_anc, _⟩ := st.mem_setR_iff.mp hv
        exact ⟨Kc, hKc, hv, st.mem_compVerts_iff.mpr (Or.inl (HComp.mem_verts_of_isAnchor hv_anc))⟩
      · rintro ⟨_, _, hv, _⟩; exact hv
    have hpw : (sK : Set (HComp G)).Pairwise fun K₁ K₂ =>
        Disjoint (st.setR ∩ st.compVerts K₁) (st.setR ∩ st.compVerts K₂) := by
      intro K₁ h1 K₂ h2 hne
      exact (st.disjoint_compVerts (st.mem_setK_iff.mp (st.finite_setK.mem_toFinset.mp h1))
        (st.mem_setK_iff.mp (st.finite_setK.mem_toFinset.mp h2)) hne).mono
        Set.inter_subset_right Set.inter_subset_right
    have hnat : ∑ Kc ∈ sK, st.compRCount Kc = ∑ i ∈ Finset.Icc 1 5, i * (st.setKi i).ncard := by
      rw [← hR, hpart, ncard_biUnion_finset_of_pairwiseDisjoint sK _ hpw]
      exact Finset.sum_congr rfl fun Kc _ => st.compRCount_eq_ncard Kc
    exact_mod_cast hnat
  have hsumRc : (∑ Kc ∈ sK.filter (fun Kc => st.IsCritical Kc), (st.compRCount Kc : ℝ)) =
      (((st.setKic 1).ncard + 2 * (st.setKic 2).ncard : ℕ) : ℝ) := by
    have hRc := st.ncard_setRc_eq
    have hfinC : {Kc : HComp G | st.IsCritical Kc}.Finite :=
      (List.finite_toSet res.comps).subset fun Kc h =>
        (st.isCenter_iff.mp (st.isRawCritical_iff.mp (st.isCritical_iff.mp h).1).1).1
    have hfilt_eq : sK.filter (fun Kc => st.IsCritical Kc) = hfinC.toFinset := by
      ext Kc
      simp only [sK, Finset.mem_filter, Set.Finite.mem_toFinset, st.mem_setK_iff,
        Set.mem_ofPred_eq, and_iff_right_iff_imp]
      exact fun h => (st.isRawCritical_iff.mp (st.isCritical_iff.mp h).1).1
    have hnat : ∑ Kc ∈ sK.filter (fun Kc => st.IsCritical Kc), st.compRCount Kc =
        (st.setKic 1).ncard + 2 * (st.setKic 2).ncard := by
      rw [← hRc, hfilt_eq]
      have hpart : st.setRc = ⋃ Kc ∈ hfinC.toFinset, (st.setR ∩ st.compVerts Kc) := by
        ext v; simp only [st.mem_setRc_iff, st.isCriticalAnchor_iff, Set.mem_iUnion,
          Set.mem_inter_iff, hfinC.mem_toFinset, exists_prop]
        constructor
        · rintro ⟨Kc, hcr, hv_anc, hv2⟩
          have hKc := (st.isRawCritical_iff.mp (st.isCritical_iff.mp hcr).1).1
          exact ⟨Kc, hcr, st.mem_setR_iff.mpr ⟨Kc, hKc, hv_anc, Or.inl hv2⟩,
            st.mem_compVerts_iff.mpr (Or.inl (HComp.mem_verts_of_isAnchor hv_anc))⟩
        · rintro ⟨Kc, hcr, hvR, hvC⟩
          have hKc := (st.isRawCritical_iff.mp (st.isCritical_iff.mp hcr).1).1
          obtain ⟨Kc', hKc', hv_anc', h2orR⟩ := st.mem_setR_iff.mp hvR
          have hEq : Kc' = Kc := by
            by_contra hne
            have hvK' := HComp.mem_verts_of_isAnchor hv_anc'
            rcases st.mem_compVerts_iff.mp hvC with hvK | ⟨S, hSm, hvS⟩
            · exact Set.disjoint_left.mp
                (res.disjoint_comps (st.isCenter_iff.mp hKc').1 (st.isCenter_iff.mp hKc).1 hne)
                hvK' hvK
            · obtain ⟨a, w, hsat⟩ := st.mem_satsOf_iff.mp hSm
              have hne' : Kc' ≠ S := fun h => by
                have hnone := (st.isCenter_iff.mp hKc').2.1
                rw [h, hsat] at hnone; cases hnone
              exact Set.disjoint_left.mp
                (res.disjoint_comps (st.isCenter_iff.mp hKc').1
                  (st.sat_mem_bad S Kc a w hsat).1 hne') hvK' hvS
          subst hEq
          rcases h2orR with h2 | hR1
          · exact ⟨Kc', hcr, hv_anc', h2⟩
          · exact absurd (st.isResponsible_iff.mpr ⟨v, hR1⟩)
              (st.not_isCritical_and_isResponsible hcr)
      have hpw : (hfinC.toFinset : Set (HComp G)).Pairwise fun K₁ K₂ =>
          Disjoint (st.setR ∩ st.compVerts K₁) (st.setR ∩ st.compVerts K₂) := by
        intro K₁ h1 K₂ h2 hne
        exact (st.disjoint_compVerts
          (st.isRawCritical_iff.mp (st.isCritical_iff.mp (hfinC.mem_toFinset.mp h1)).1).1
          (st.isRawCritical_iff.mp (st.isCritical_iff.mp (hfinC.mem_toFinset.mp h2)).1).1 hne).mono
          Set.inter_subset_right Set.inter_subset_right
      rw [hpart, ncard_biUnion_finset_of_pairwiseDisjoint hfinC.toFinset _ hpw]
      exact Finset.sum_congr rfl fun Kc _ => st.compRCount_eq_ncard Kc
    exact_mod_cast hnat
  have hcharge_le : ((matchedVertsMC res st.rescueGraph).ncard : ℝ) ≤ ∑ Kc ∈ sK, sPrime Kc := by
    rw [← hsumS]
    have hsplit : ∑ Kc ∈ sK, sPrime Kc =
        (∑ Kc ∈ sK, (st.compS Kc : ℝ)) +
        (4 * r - 6) * (∑ Kc ∈ sK.filter (fun Kc => ¬st.IsCritical Kc), (st.compRCount Kc : ℝ)) -
        (8 - 4 * r) * (∑ Kc ∈ sK.filter (fun Kc => st.IsCritical Kc), (st.compRCount Kc : ℝ)) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not sK (fun Kc => st.IsCritical Kc) sPrime).symm
      rw [h1]
      have ha : ∑ Kc ∈ sK.filter (fun Kc => st.IsCritical Kc), sPrime Kc =
          (∑ Kc ∈ sK.filter (fun Kc => st.IsCritical Kc), (st.compS Kc : ℝ)) -
          (8 - 4 * r) * (∑ Kc ∈ sK.filter (fun Kc => st.IsCritical Kc),
            (st.compRCount Kc : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun Kc hKc => ?_
        have hcr := (Finset.mem_filter.mp hKc).2
        simp [sPrime, hcr]
      have hb : ∑ Kc ∈ sK.filter (fun Kc => ¬st.IsCritical Kc), sPrime Kc =
          (∑ Kc ∈ sK.filter (fun Kc => ¬st.IsCritical Kc), (st.compS Kc : ℝ)) +
          (4 * r - 6) * (∑ Kc ∈ sK.filter (fun Kc => ¬st.IsCritical Kc),
            (st.compRCount Kc : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun Kc hKc => ?_
        have hnc := (Finset.mem_filter.mp hKc).2
        simp [sPrime, hnc]
      have hs_all := Finset.sum_filter_add_sum_filter_not sK (fun Kc => st.IsCritical Kc)
        (fun Kc => (st.compS Kc : ℝ))
      rw [ha, hb]; linarith
    rw [hsplit]
    have hR_split := Finset.sum_filter_add_sum_filter_not sK (fun Kc => st.IsCritical Kc)
      (fun Kc => (st.compRCount Kc : ℝ))
    have hdiff_ge : (5 * r - 7) / 7 *
        (∑ Kc ∈ sK.filter (fun Kc => st.IsCritical Kc), (st.compRCount Kc : ℝ)) ≤
        ∑ Kc ∈ sK.filter (fun Kc => ¬st.IsCritical Kc), (st.compRCount Kc : ℝ) := by
      rw [hsumRc]; linarith [hsumR, hsumRc, hR_split, hratio_mul]
    have hmul : (8 - 4 * r) *
        (∑ Kc ∈ sK.filter (fun Kc => st.IsCritical Kc), (st.compRCount Kc : ℝ)) ≤
        (4 * r - 6) *
        (∑ Kc ∈ sK.filter (fun Kc => ¬st.IsCritical Kc), (st.compRCount Kc : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hdiff_ge h4r6_pos.le
      calc (8 - 4 * r) * (∑ Kc ∈ sK.filter (fun Kc => st.IsCritical Kc), (st.compRCount Kc : ℝ))
          = (4 * r - 6) * ((5 * r - 7) / 7 *
              (∑ Kc ∈ sK.filter (fun Kc => st.IsCritical Kc), (st.compRCount Kc : ℝ))) := by
            rw [← mul_assoc, ← mul_div_assoc, hcharge_id]
        _ ≤ _ := h1
    linarith
  -- Step B: For every `Kc ∈ sK`, `sPrime Kc ≤ (4 / 5) * r * (st.effCompOpt Kc : ℝ)` (all 21 cases
  -- from Fact 3!).
  have hpointwise : ∀ Kc ∈ sK, sPrime Kc ≤ (4 / 5 : ℝ) * r * (st.effCompOpt Kc : ℝ) := by
    intro Kc hKc_fin
    have hKc : st.IsCenter Kc := st.mem_setK_iff.mp (st.finite_setK.mem_toFinset.mp hKc_fin)
    have hf3 := fact03 st
    have hrle5 := (st.compRCount_eq hKc).2
    have hrcases : st.compRCount Kc = 0 ∨ st.compRCount Kc = 1 ∨ st.compRCount Kc = 2 ∨
        st.compRCount Kc = 3 ∨ st.compRCount Kc = 4 ∨ st.compRCount Kc = 5 := by omega
    rcases hrcases with hi | hi | hi | hi | hi | hi
    · -- `K ∈ 𝒦₀`.
      have hKi : Kc ∈ st.setKi 0 := st.mem_setKi_iff.mpr ⟨hKc, hi⟩
      have hlt := (hf3.1 Kc hKi).1
      have hnc : ¬st.IsCritical Kc := fun h => by
        have hsum := (st.compRCount_eq hKc).1
        rcases (st.rawCritical_structure (st.isCritical_iff.mp h).1).1 with h1 | h2 <;> omega
      simp only [sPrime, hnc, ↓reduceIte, hi, Nat.cast_zero, mul_zero, add_zero]
      have hltR : (11 : ℝ) * (st.compS Kc : ℝ) < 14 * (st.effCompOpt Kc : ℝ) := by
        exact_mod_cast hlt
      have ho_nn : (0 : ℝ) ≤ (st.effCompOpt Kc : ℝ) := Nat.cast_nonneg _
      nlinarith
    · -- `K ∈ 𝒦₁`: either `𝒦_{1,c}` or `𝒦₁ \ 𝒦_{1,c}`.
      have hKi : Kc ∈ st.setKi 1 := st.mem_setKi_iff.mpr ⟨hKc, hi⟩
      by_cases hcr : st.IsCritical Kc
      · simp only [sPrime, hcr, ↓reduceIte, hi, Nat.cast_one, mul_one]
        obtain ⟨p, hp, hb, ha⟩ := hf3.2.1 Kc (st.mem_setKic_iff.mpr ⟨hKi, hcr⟩)
        rcases hp with rfl | rfl <;> dsimp only at ha hb <;> nlinarith
      · simp only [sPrime, hcr, ↓reduceIte, hi, Nat.cast_one, mul_one]
        obtain ⟨p, hp, hb, ha⟩ := hf3.2.2.1 Kc ⟨hKi, fun h => hcr (st.mem_setKic_iff.mp h).2⟩
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at ha hb <;> nlinarith
    · -- `K ∈ 𝒦₂`: either `𝒦_{2,c}` or `𝒦₂ \ 𝒦_{2,c}`.
      have hKi : Kc ∈ st.setKi 2 := st.mem_setKi_iff.mpr ⟨hKc, hi⟩
      by_cases hcr : st.IsCritical Kc
      · simp only [sPrime, hcr, ↓reduceIte, hi, Nat.cast_ofNat]
        obtain ⟨p, hp, hb, ha⟩ := hf3.2.2.2.1 Kc (st.mem_setKic_iff.mpr ⟨hKi, hcr⟩)
        rcases hp with rfl | rfl | rfl <;> dsimp only at ha hb <;> nlinarith
      · simp only [sPrime, hcr, ↓reduceIte, hi, Nat.cast_ofNat]
        obtain ⟨p, hp, hb, ha⟩ := hf3.2.2.2.2.1 Kc ⟨hKi, fun h => hcr (st.mem_setKic_iff.mp h).2⟩
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp only at ha hb <;> nlinarith
    · -- `K ∈ 𝒦₃`: non-critical!
      have hKi : Kc ∈ st.setKi 3 := st.mem_setKi_iff.mpr ⟨hKc, hi⟩
      have hnc : ¬st.IsCritical Kc := fun h => by
        have hsum := (st.compRCount_eq hKc).1
        have hnr := st.not_isCritical_and_isResponsible h
        have hr0 : st.respAnchorCount Kc = 0 := by
          by_contra hne; rw [RescueState.respAnchorCount_eq] at hne
          obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero hne
          exact hnr (st.isResponsible_iff.mpr ⟨v, hv⟩)
        rcases (st.rawCritical_structure (st.isCritical_iff.mp h).1).1 with h1 | h2 <;> omega
      simp only [sPrime, hnc, ↓reduceIte, hi, Nat.cast_ofNat]
      obtain ⟨p, hp, hb, ha⟩ := hf3.2.2.2.2.2.1 Kc hKi
      rcases hp with rfl | rfl | rfl <;> dsimp only at ha hb <;> nlinarith
    · -- `K ∈ 𝒦₄`: non-critical!
      have hKi : Kc ∈ st.setKi 4 := st.mem_setKi_iff.mpr ⟨hKc, hi⟩
      have hnc : ¬st.IsCritical Kc := fun h => by
        have hsum := (st.compRCount_eq hKc).1
        have hnr := st.not_isCritical_and_isResponsible h
        have hr0 : st.respAnchorCount Kc = 0 := by
          by_contra hne; rw [RescueState.respAnchorCount_eq] at hne
          obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero hne
          exact hnr (st.isResponsible_iff.mpr ⟨v, hv⟩)
        rcases (st.rawCritical_structure (st.isCritical_iff.mp h).1).1 with h1 | h2 <;> omega
      simp only [sPrime, hnc, ↓reduceIte, hi, Nat.cast_ofNat]
      obtain ⟨hb, ha⟩ := hf3.2.2.2.2.2.2.1 Kc hKi
      nlinarith
    · -- `K ∈ 𝒦₅`: non-critical!
      have hKi : Kc ∈ st.setKi 5 := st.mem_setKi_iff.mpr ⟨hKc, hi⟩
      have hnc : ¬st.IsCritical Kc := fun h => by
        have hsum := (st.compRCount_eq hKc).1
        have hnr := st.not_isCritical_and_isResponsible h
        have hr0 : st.respAnchorCount Kc = 0 := by
          by_contra hne; rw [RescueState.respAnchorCount_eq] at hne
          obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero hne
          exact hnr (st.isResponsible_iff.mpr ⟨v, hv⟩)
        rcases (st.rawCritical_structure (st.isCritical_iff.mp h).1).1 with h1 | h2 <;> omega
      simp only [sPrime, hnc, ↓reduceIte, hi, Nat.cast_ofNat]
      obtain ⟨hb, ha⟩ := hf3.2.2.2.2.2.2.2 Kc hKi
      nlinarith
  -- Combine Step A, Step B, and Lemma 5 (`4 * opt G ≤ 5 * |V(M_C)|`).
  have hsum_le : ∑ Kc ∈ sK, sPrime Kc ≤ (4 / 5 : ℝ) * r * (st.step4Alg : ℝ) := by
    calc ∑ Kc ∈ sK, sPrime Kc ≤ ∑ Kc ∈ sK, ((4 / 5 : ℝ) * r * (st.effCompOpt Kc : ℝ)) :=
          Finset.sum_le_sum hpointwise
      _ = (4 / 5 : ℝ) * r * ∑ Kc ∈ sK, (st.effCompOpt Kc : ℝ) := by rw [← Finset.mul_sum]
      _ = (4 / 5 : ℝ) * r * (st.step4Alg : ℝ) := by
          congr 1; rw [RescueState.step4Alg, Nat.cast_sum]
  have hlem5 : (4 : ℝ) * (opt G : ℝ) ≤ 5 * ((matchedVertsMC res st.rescueGraph).ncard : ℝ) := by
    exact_mod_cast st.four_mul_opt_le
  linarith

end Lemmas18And19

section AlgorithmAndTheorem01

universe u

/-- Core recursive construction implementing Steps 0–5 of Section 3.6 (`main.tex:1880–1937`) by
structural recursion on an upper bound `n` on `|V(G)|`, returning a feasible packing and the
recursion depth together with their approximation and depth invariants. -/
private noncomputable def mpc4ApproxAux :
    ∀ (n : ℕ) {V : Type u} [Finite V] (G : SimpleGraph V), Nat.card V ≤ n →
      { p : Set G.Subgraph × ℕ //
        IsFeasiblePacking G p.1 ∧
        (opt G : ℝ) ≤ approxRatio * (packingOrder p.1 : ℝ) ∧
        p.2 ≤ Nat.card V / 5 }
  | 0, V, _, G, hn => by
    classical
    have hopt : ∃ ℱ, IsFeasiblePacking G ℱ ∧ packingOrder ℱ = opt G := exists_opt_packing G
    let ℱ := hopt.choose
    have hℱ := hopt.choose_spec
    exact ⟨(ℱ, 0), hℱ.1, by
      rw [hℱ.2]
      have h1 := approxRatio_gt_one
      have hnn : (0 : ℝ) ≤ (opt G : ℝ) := Nat.cast_nonneg _
      nlinarith, Nat.zero_le _⟩
  | n + 1, V, _, G, hn => by
    classical
    by_cases hle4 : Nat.card V ≤ 4
    · -- **Step 0**: `|V(G)| ≤ 4` — return an optimal solution by brute-force search.
      have hopt := exists_opt_packing G
      let ℱ := hopt.choose
      have hℱ := hopt.choose_spec
      exact ⟨(ℱ, 0), hℱ.1, by
        rw [hℱ.2]
        have h1 := approxRatio_gt_one
        have hnn : (0 : ℝ) ≤ (opt G : ℝ) := Nat.cast_nonneg _
        nlinarith, Nat.zero_le _⟩
    · -- **Steps 1–3**: compute `H` (Phase 1), initial `RescueState` (Phase 2), and terminal `st`
      -- (Operations 1–3).
      let res : Phase1Result G := (exists_phase1Result G).some
      let st₀ : RescueState res := (RescueState.exists res).some
      have hterm_ex := lemma16_exists_terminal st₀
      let st : RescueState res := hterm_ex.choose_spec.choose
      have hterm : ¬OpApplicable st := hterm_ex.choose_spec.choose_spec.2.2
      by_cases hstep4 : (∀ Kc, ¬st.IsCritical Kc) ∨
          (5 / 7 : ℝ) * approxRatio *
            (((st.setKic 1).ncard + 2 * (st.setKic 2).ncard : ℕ) : ℝ) <
          ((∑ i ∈ Finset.Icc 1 5, i * (st.setKi i).ncard : ℕ) : ℝ)
      · -- **Step 4**: output disjoint union of `OPT(K)` across `K ∈ 𝒦`, recursion depth `0`.
        have h4 := st.exists_step4_packing
        let ℱ := h4.choose
        have hℱ := h4.choose_spec
        refine ⟨(ℱ, 0), hℱ.1, ?_, Nat.zero_le _⟩
        have hstep_le : (st.step4Alg : ℝ) ≤ (packingOrder ℱ : ℝ) := by exact_mod_cast hℱ.2
        have hr_pos := approxRatio_pos
        rcases hstep4 with hnc | hrat
        · have h18 := (lemma18_le st hnc).2
          have h35 := thirtyFive_div_twentyTwo_lt_approxRatio
          have hnn : (0 : ℝ) ≤ (st.step4Alg : ℝ) := Nat.cast_nonneg _
          nlinarith
        · by_cases hex : ∃ Kc, st.IsCritical Kc
          · obtain ⟨Kc₀, hKc₀⟩ := hex
            obtain ⟨a, ha_anc, ha2⟩ :=
              (st.rawCritical_structure (st.isCritical_iff.mp hKc₀).1).2.1
            have hne : st.setRc.Nonempty :=
              ⟨a, st.mem_setRc_iff.mpr ⟨Kc₀, st.isCriticalAnchor_iff.mpr ⟨hKc₀, ha_anc, ha2⟩⟩⟩
            have hpos : 0 < st.setRc.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
            rw [st.ncard_setRc_eq] at hpos
            have hden_pos : (0 : ℝ) <
                (((st.setKic 1).ncard + 2 * (st.setKic 2).ncard : ℕ) : ℝ) := by
              exact_mod_cast hpos
            have h19 := lemma19 st ⟨Kc₀, hKc₀⟩ ((lt_div_iff₀ hden_pos).mpr hrat)
            nlinarith
          · push Not at hex
            have h18 := (lemma18_le st hex).2
            have h35 := thirtyFive_div_twentyTwo_lt_approxRatio
            have hnn : (0 : ℝ) ≤ (st.step4Alg : ℝ) := Nat.cast_nonneg _
            nlinarith
      · -- **Step 5**: recurse on `G_c` and combine with `⋃_{v ∈ R_c} P_v`.
        push Not at hstep4
        obtain ⟨hcrit, hratio_le⟩ := hstep4
        have hRc_ne : st.setRc.Nonempty := by
          obtain ⟨Kc₀, hKc₀_cr⟩ := hcrit
          obtain ⟨a, ha_anc, ha2⟩ :=
            (st.rawCritical_structure (st.isCritical_iff.mp hKc₀_cr).1).2.1
          exact ⟨a, st.mem_setRc_iff.mpr ⟨Kc₀, st.isCriticalAnchor_iff.mpr ⟨hKc₀_cr, ha_anc, ha2⟩⟩⟩
        have hcard_drop : Nat.card {v : V // v ∈ (st.setRc ∪ st.setUc)ᶜ} + 5 ≤ Nat.card V :=
          st.card_graphGc_add_five_le hRc_ne
        let recRes := mpc4ApproxAux n st.graphGc (by omega)
        have hlift := st.lift_packing_graphGc recRes.2.1
        let ℱ_rec := hlift.choose
        have hℱ_rec := hlift.choose_spec
        have hRc_pack := st.exists_fivePath_packing_Rc
        let ℱ_c := hRc_pack.choose
        have hℱ_c := hRc_pack.choose_spec
        have hdisj : Disjoint (packingVertices ℱ_rec) (packingVertices ℱ_c) := by
          rw [hℱ_rec.2.1]
          refine Disjoint.mono (fun x hx => ?_) hℱ_c.2.1 disjoint_compl_left
          obtain ⟨y, _, rfl⟩ := hx
          exact y.2
        refine ⟨(ℱ_rec ∪ ℱ_c, recRes.1.2 + 1), hℱ_rec.1.union hℱ_c.1 hdisj, ?_, ?_⟩
        · have hord_union : packingOrder (ℱ_rec ∪ ℱ_c) =
              packingOrder recRes.1.1 + packingOrder ℱ_c := by
            rw [packingOrder_union_of_disjoint hdisj, hℱ_rec.2.2]
          rw [hord_union, Nat.cast_add]
          have hlem17 : (opt G : ℝ) ≤ (opt st.graphGc : ℝ) +
              7 * ((∑ i ∈ Finset.Icc 1 5, i * (st.setKi i).ncard : ℕ) : ℝ) := by
            exact_mod_cast lemma17 st hterm
          have hih : (opt st.graphGc : ℝ) ≤ approxRatio * (packingOrder recRes.1.1 : ℝ) :=
            recRes.2.2.1
          have h5Rc : (5 : ℝ) * (((st.setKic 1).ncard + 2 * (st.setKic 2).ncard : ℕ) : ℝ) ≤
              (packingOrder ℱ_c : ℝ) := by
            have h5nat :
                5 * ((st.setKic 1).ncard + 2 * (st.setKic 2).ncard) ≤ packingOrder ℱ_c := by
              have hle : 5 * st.setRc.ncard ≤ packingOrder ℱ_c := hℱ_c.2.2
              have heq := st.ncard_setRc_eq
              omega
            exact_mod_cast h5nat
          have hr_pos : 0 < approxRatio := approxRatio_pos
          nlinarith
        · have hd := recRes.2.2.2
          omega

/-- The `MPC_v^{4+}` approximation algorithm of Section 3.6 (`main.tex:1880–1937`), returning a
feasible `4⁺`-path packing of `G`. -/
noncomputable def mpc4Approx {V : Type u} [Finite V] (G : SimpleGraph V) : Set G.Subgraph :=
  (mpc4ApproxAux (Nat.card V) G le_rfl).1.1

/-- Recursion depth of `mpc4Approx G`. -/
noncomputable def mpc4ApproxDepth {V : Type u} [Finite V] (G : SimpleGraph V) : ℕ :=
  (mpc4ApproxAux (Nat.card V) G le_rfl).1.2

/-- Total number of vertices covered by the algorithm's output (`alg(G)`). -/
noncomputable def alg {V : Type u} [Finite V] (G : SimpleGraph V) : ℕ :=
  packingOrder (mpc4Approx G)

/-- **Theorem 1 (approximation ratio, `thm01`, `main.tex:2115`)**: For every finite simple graph
`G`, `mpc4Approx G` is a feasible `4⁺`-path packing with approximation ratio at most
`r = (15 + √505) / 20 < 1.874`. -/
theorem thm01_approx {V : Type u} [Finite V] (G : SimpleGraph V) :
    IsFeasiblePacking G (mpc4Approx G) ∧
    (opt G : ℝ) ≤ approxRatio * (alg G : ℝ) ∧
    approxRatio < 1.874 := by
  have h := (mpc4ApproxAux (Nat.card V) G le_rfl).2
  exact ⟨h.1, h.2.1, by linarith [approxRatio_lt]⟩

/-- **Theorem 1 (running-time bound, `thm01`, `main.tex:2117–2126`)**: The recursion depth of
`mpc4Approx G` is at most `n / 5`, and combining per-call Step 1–3 costs (`≤ 288 * min(m^2 n, n^4)`
from Lemma 4 plus `≤ 4 * n * m` from Lemma 16) across at most `n / 5 + 1` calls gives total running
time `O(min(m^2 n^2, n^5))` (explicitly bounded by `292 * min(m^2 n^2, n^5)` for `1 ≤ m, n`). -/
theorem thm01_time_bound {V : Type u} [Finite V] (G : SimpleGraph V) :
    mpc4ApproxDepth G ≤ Nat.card V / 5 ∧
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m ≤ n * n →
      (n / 5 + 1) * (288 * min (m ^ 2 * n) (n ^ 4) + 4 * n * m) ≤
        292 * min (m ^ 2 * n ^ 2) (n ^ 5) := by
  refine ⟨(mpc4ApproxAux (Nat.card V) G le_rfl).2.2.2, ?_⟩
  intro m n hm hn hmn
  have hdepth : n / 5 + 1 ≤ n := by omega
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have h4nm_m : 4 * n * m ≤ 4 * (m ^ 2 * n) := by nlinarith
  have hn3 : n * m ≤ n ^ 3 := by nlinarith
  have h4nm_n : 4 * n * m ≤ 4 * n ^ 4 := by nlinarith
  have hper : 288 * min (m ^ 2 * n) (n ^ 4) + 4 * n * m ≤ 292 * min (m ^ 2 * n) (n ^ 4) := by
    omega
  have hmul : (n / 5 + 1) * (292 * min (m ^ 2 * n) (n ^ 4)) ≤
      n * (292 * min (m ^ 2 * n) (n ^ 4)) :=
    Nat.mul_le_mul_right _ hdepth
  have hmin : n * min (m ^ 2 * n) (n ^ 4) = min (m ^ 2 * n ^ 2) (n ^ 5) := by
    rcases le_total (m ^ 2 * n) (n ^ 4) with h | h
    · have h' : m ^ 2 * n ^ 2 ≤ n ^ 5 := by
        have := Nat.mul_le_mul_left n h; linarith
      rw [min_eq_left h, min_eq_left h']; ring
    · have h' : n ^ 5 ≤ m ^ 2 * n ^ 2 := by
        have := Nat.mul_le_mul_left n h; linarith
      rw [min_eq_right h, min_eq_right h']; ring
  calc (n / 5 + 1) * (288 * min (m ^ 2 * n) (n ^ 4) + 4 * n * m)
      ≤ (n / 5 + 1) * (292 * min (m ^ 2 * n) (n ^ 4)) := Nat.mul_le_mul_left _ hper
    _ ≤ n * (292 * min (m ^ 2 * n) (n ^ 4)) := hmul
    _ = 292 * (n * min (m ^ 2 * n) (n ^ 4)) := by ring
    _ = 292 * min (m ^ 2 * n ^ 2) (n ^ 5) := by rw [hmin]

end AlgorithmAndTheorem01

section NonVacuityWitnesses

/-- Concrete non-degenerate intended-domain witness (`P₆` on `Fin 6`): proves `opt P₆ = 6`,
`4 ≤ alg P₆`, and joint satisfiability of `Phase1Result`, terminal `RescueState` (`¬OpApplicable`),
and Theorem 1 on a nontrivial graph (`|V| = 6 > 4`, `opt > 0`, `alg > 0`). -/
theorem witness_path6_nonvacuous :
    ∃ (G : SimpleGraph (Fin 6)) (res : Phase1Result G) (st : RescueState res),
      ¬OpApplicable st ∧ opt G = 6 ∧ 4 ≤ alg G ∧ (opt G : ℝ) ≤ approxRatio * (alg G : ℝ) := by
  let G : SimpleGraph (Fin 6) := {
    Adj x y := (x.1 + 1 = y.1) ∨ (y.1 + 1 = x.1)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun x h => by omega⟩
  }
  have hvp : IsVertexPath G [0, 1, 2, 3, 4, 5] := by
    rw [isVertexPath_iff]
    refine ⟨by decide, ?_, by simp⟩
    exact List.isChain_cons_cons.mpr ⟨Or.inl rfl,
      List.isChain_cons_cons.mpr ⟨Or.inl rfl,
        List.isChain_cons_cons.mpr ⟨Or.inl rfl,
          List.isChain_cons_cons.mpr ⟨Or.inl rfl,
            List.isChain_cons_cons.mpr ⟨Or.inl rfl, by simp⟩⟩⟩⟩⟩
  have hopt6 : opt G = 6 := by
    apply le_antisymm
    · obtain ⟨ℱ, _, hord⟩ := exists_opt_packing G
      rw [← hord, packingOrder_eq_ncard]
      exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
        (by rw [Set.ncard_univ, Nat.card_fin])
    · have hge := opt_ge_sum_of_disjoint_vertexPaths (H := G) [[0, 1, 2, 3, 4, 5]]
        (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact ⟨hvp, by simp⟩)
        (by simp)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil] at hge
      omega
  obtain ⟨res⟩ := exists_phase1Result G
  obtain ⟨st₀⟩ := RescueState.exists res
  obtain ⟨_, st, _, _, hterm⟩ := lemma16_exists_terminal st₀
  have hthm := thm01_approx G
  have halg4 : 4 ≤ alg G := by
    have h1 : (6 : ℝ) ≤ approxRatio * (alg G : ℝ) := by
      have h2 := hthm.2.1
      rw [hopt6] at h2
      exact_mod_cast h2
    have hlt := approxRatio_lt
    by_contra hlt4
    have hle3 : (alg G : ℝ) ≤ 3 := by exact_mod_cast (show alg G ≤ 3 by omega)
    nlinarith [approxRatio_pos]
  exact ⟨G, res, st, hterm, hopt6, halg4, hthm.2.1⟩

end NonVacuityWitnesses

end Papers.arxiv_2304_12779
