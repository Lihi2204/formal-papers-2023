module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Kordonis, Petros Maragos,
   "Revisiting Tropical Polynomial Division: Theory, Algorithms and Application to Neural
   Networks", arXiv:2306.15157 (v1), https://arxiv.org/abs/2306.15157v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2306_15157.ExistenceAndExact

import PaperLib.Analysis.PolyhedralBanach.Polytope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Structural Properties, Newton-Polytope Characterizations, and Dimensionality Reduction

Nontrivial versus effective tropical polynomial division, polyhedrality and polytope structure of
the candidate-slope set $C$, idempotence of remainder division, Galois closure properties of
iterated division, and affine/orthonormal dimensionality reduction (`arXiv:2306.15157v1`), verified
under standard Lean axioms.

## Source correspondence and errata

* Section III: nontrivial/effective division (`L252`), Proposition 3
  (`\label{EffectiveProp}`, Appendix `\label{Proof2}`), Remark 2 (`L264–268`), polyhedrality and
  polytope theorem for $C$ (`\label{SetC}`, `L279`, `L510`), Proposition 4 (`\label{Prop_setC}`,
  Appendix `\label{Proof3}`), Corollary 1 (`\label{Corollary_DimRed}`, Appendix
  `\label{Corollary_DimRedProof}`), and Remark 3.
* Erratum in Proposition 3(b) (`TropicalDivisionArxiv.tex:259`, `1437`, `arXiv:2306.15157v1`):
  dividing $p$ by $q = Q(p, d)$ need not recover $d$ or $r = R(p, d)$ because $d \mapsto Q(p, d)$
  forms an antitone Galois connection (`counterexample_effectiveProp_b`,
  `counterexample_effectiveProp_b_ex1`); `eval_le_quotientPoly_quotientPoly`,
  `eval_remainderPoly_quotientPoly_le`, `quotientPoly_quotientPoly_quotientPoly`, and
  `divisionPair_swap_of_exact` establish the sharp closure inequalities, triple-quotient law, and
  exact-division swap symmetry.
* Erratum in Corollary 1 (`TropicalDivisionArxiv.tex:293–302`, `1479`, `arXiv:2306.15157v1`):
  nontrivial division forces $\hat a_k + \tilde a_j \in \mathrm{Newt}(p)$, which is invariant
  under opposite translations outside $\mathrm{span}\{a_i\}$ (`counterexample_corollary_dimRed`);
  `vectorSpan_slope_le_of_isNontrivialDivision` proves unconditional affine-direction inclusion
  and `span_slope_le_iff_exists_mem_span` gives the sharp linear-span criterion.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2306_15157

/-! ### 1. Private Algebraic and Polyhedral Helpers -/

private lemma add_sup_distrib_withBot (a b c : WithBot ℝ) :
    (a ⊔ b) + c = (a + c) ⊔ (b + c) := by
  cases a with
  | bot => simp
  | coe ra =>
    cases b with
    | bot => simp
    | coe rb =>
      cases c with
      | bot => simp
      | coe rc =>
        rw [← WithBot.coe_max, ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add,
          ← WithBot.coe_max]
        exact congrArg WithBot.some (max_add_add_right ra rb rc).symm

private lemma add_coe_zero_withBot (u : WithBot ℝ) : u + ((0 : ℝ) : WithBot ℝ) = u := by
  cases u <;> simp

private lemma withBot_le_of_add_le_add_right {u v : WithBot ℝ} {r : ℝ}
    (h : u + (r : WithBot ℝ) ≤ v + (r : WithBot ℝ)) : u ≤ v := by
  cases u with
  | bot => exact bot_le
  | coe ru =>
    cases v with
    | bot =>
      rw [← WithBot.coe_add, WithBot.bot_add] at h
      exact absurd h (not_le_of_gt (WithBot.bot_lt_coe _))
    | coe rv =>
      rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h
      exact WithBot.coe_le_coe.mpr (by linarith)

private lemma eq_vec1 (v : Fin 1 → ℝ) : v = ![v 0] := by ext k; rw [Subsingleton.elim k 0]; rfl
private lemma eq_vec2 (v : Fin 2 → ℝ) : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl

private lemma evalReal_le_iff {n : ℕ} (p : TropPoly n) (hp : 0 < p.numTerms) (x : Fin n → ℝ)
    (c : ℝ) :
    p.evalReal hp x ≤ c ↔ ∀ i : Fin p.numTerms, dotProduct (p.slope i) x + p.intercept i ≤ c := by
  rw [TropPoly.evalReal_def, Finset.sup'_le_iff]; simp

private lemma term_val_le_evalReal {n : ℕ} (p : TropPoly n) (hp : 0 < p.numTerms)
    (k : Fin p.numTerms) (x : Fin n → ℝ) (val : ℝ)
    (hval : dotProduct (p.slope k) x + p.intercept k = val) : val ≤ p.evalReal hp x :=
  hval ▸ p.term_le_evalReal hp k x

private lemma mem_Icc_of_mem_newtonPolytope_1d {p : TropPoly 1} {lo hi : ℝ}
    (h : ∀ i : Fin p.numTerms, lo ≤ p.slope i 0 ∧ p.slope i 0 ≤ hi) {u : Fin 1 → ℝ}
    (hu : u ∈ p.newtonPolytope) : lo ≤ u 0 ∧ u 0 ≤ hi := by
  have hconv : Convex ℝ {v : Fin 1 → ℝ | lo ≤ v 0 ∧ v 0 ≤ hi} := fun x hx y hy a b ha hb hab ↦ by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨?_, ?_⟩
    · calc lo = (a + b) * lo := by rw [hab, one_mul]
        _ = a * lo + b * lo := add_mul a b lo
        _ ≤ a * x 0 + b * y 0 :=
          add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
    · calc a * x 0 + b * y 0
        ≤ a * hi + b * hi :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
        _ = (a + b) * hi := (add_mul a b hi).symm
        _ = hi := by rw [hab, one_mul]
  rw [TropPoly.newtonPolytope_def] at hu
  exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i) hconv hu

/-! ### 2. Candidate-Slope Polytope $C$ and Nontrivial vs. Effective Division -/

/-- The Newton polytope `p.newtonPolytope` is a convex polyhedron in `ℝ^n`. -/
theorem TropPoly.isConvexPolyhedron_newtonPolytope {n : ℕ} (p : TropPoly n) :
    TauCeti.IsConvexPolyhedron p.newtonPolytope := by
  rcases eq_or_ne p.numTerms 0 with hp0 | hp_ne
  · have hemp : p.newtonPolytope = ∅ := Set.not_nonempty_iff_eq_empty.mp fun hne ↦
      (TropPoly.newtonPolytope_nonempty_iff.mp hne).ne' hp0
    have hset : p.newtonPolytope =
        {x : Fin n → ℝ | ContinuousAffineMap.const ℝ (Fin n → ℝ) (1 : ℝ) x ≤ 0} := by
      rw [hemp]; ext x; simp
    exact hset ▸ TauCeti.isConvexPolyhedron_setOf_le
      (ContinuousAffineMap.const ℝ (Fin n → ℝ) (1 : ℝ))
  · have hne : p.newtonPolytope.Nonempty :=
      TropPoly.newtonPolytope_nonempty_iff.mpr (Nat.pos_of_ne_zero hp_ne)
    exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
      ⟨hne, p.isPolytope_newtonPolytope⟩).isConvexPolyhedron

/-- The candidate-slope set `newtonQuotientSet p d` is a convex polyhedron in `ℝ^n`. -/
theorem isConvexPolyhedron_newtonQuotientSet {n : ℕ} (p d : TropPoly n) :
    TauCeti.IsConvexPolyhedron (newtonQuotientSet p d) := by
  classical
  let shift : Fin d.numTerms → ((Fin n → ℝ) →ᴬ[ℝ] (Fin n → ℝ)) := fun j ↦
    ContinuousAffineMap.id ℝ (Fin n → ℝ) +
      ContinuousAffineMap.const ℝ (Fin n → ℝ) (d.slope j)
  have heq : newtonQuotientSet p d =
      ⋂ j ∈ (Finset.univ : Finset (Fin d.numTerms)), shift j ⁻¹' p.newtonPolytope := by
    ext c; simp [mem_newtonQuotientSet_iff, shift]
  rw [heq]
  suffices ∀ s : Finset (Fin d.numTerms),
      TauCeti.IsConvexPolyhedron (⋂ j ∈ s, shift j ⁻¹' p.newtonPolytope) from
    this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
    exact TauCeti.isConvexPolyhedron_univ
  | insert j s hj ih =>
    rw [Finset.set_biInter_insert]
    exact ((TropPoly.isConvexPolyhedron_newtonPolytope p).preimage (shift j)).inter ih

/-- Whenever `0 < d.numTerms`, `newtonQuotientSet p d` is a convex polytope in `ℝ^n`. -/
theorem isPolytope_newtonQuotientSet {n : ℕ} {p d : TropPoly n} (hd : 0 < d.numTerms) :
    Convex.IsPolytope (newtonQuotientSet p d) := by
  by_cases hne : (newtonQuotientSet p d).Nonempty
  · exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      ⟨hne, isCompact_newtonQuotientSet hd, isConvexPolyhedron_newtonQuotientSet p d⟩).2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Convex.isPolytope_empty

/-- When `0 < d.numTerms`, tropical division of `p` by `d` is nontrivial if and only if
`quotientPoly p d` has at least one finite term. -/
theorem isNontrivialDivision_iff_quotientPoly_pos {n : ℕ} {p d : TropPoly n}
    (hd : 0 < d.numTerms) : IsNontrivialDivision p d ↔ 0 < (quotientPoly p d).numTerms := by
  rw [isNontrivialDivision_iff]
  refine ⟨fun ⟨q, hq, x, hlt⟩ ↦ ?_, fun hq_pos ↦ ?_⟩
  · rw [hq.eval_eq_quotientPoly hd x] at hlt
    exact Nat.pos_of_ne_zero fun h0 ↦ (ne_of_gt hlt) (TropPoly.eval_eq_bot_iff.mpr h0)
  · exact ⟨quotientPoly p d, quotientPoly_isQuotient p d hd, 0,
      ((quotientPoly p d).coe_evalReal hq_pos 0) ▸ WithBot.bot_lt_coe _⟩

/-- When `0 < d.numTerms`, tropical division of `p` by `d` is effective if and only if
`remainderPoly p d` differs from `p` at some point `x ∈ ℝ^n`. -/
theorem isEffectiveDivision_iff_remainderPoly_ne {n : ℕ} {p d : TropPoly n}
    (hd : 0 < d.numTerms) :
    IsEffectiveDivision p d ↔ ∃ x : Fin n → ℝ, (remainderPoly p d).eval x ≠ p.eval x := by
  rw [isEffectiveDivision_iff]
  exact ⟨fun ⟨_, _, hpair, x, hne⟩ ↦ ⟨x, (hpair.eval_eq_remainderPoly hd x) ▸ hne⟩,
    fun ⟨x, hne⟩ ↦ ⟨quotientPoly p d, remainderPoly p d,
      isDivisionPair_quotientPoly_remainderPoly p d hd, x, hne⟩⟩

/-- Every effective tropical division has a nontrivial canonical quotient `quotientPoly p d`
with `0 < (quotientPoly p d).numTerms`. -/
theorem isEffectiveDivision_imp_isNontrivialDivision {n : ℕ} {p d : TropPoly n}
    (hd : 0 < d.numTerms)
    (heff : ∃ x : Fin n → ℝ, (remainderPoly p d).eval x ≠ p.eval x) :
    0 < (quotientPoly p d).numTerms :=
  (isNontrivialDivision_iff_quotientPoly_pos hd).mp
    ((isEffectiveDivision_iff_remainderPoly_ne hd).mpr heff).isNontrivialDivision

/-- When `0 < d.numTerms`, the monomial intercept upper bound `monomialBound p d a` is bounded
above by a finite real number and therefore never equals `⊤`. -/
theorem monomialBound_ne_top {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms)
    (a : Fin n → ℝ) : monomialBound p d a ≠ ⊤ := by
  rw [monomialBound_eq_iInf p d hd a]; intro htop
  have h0 : polyDiff p d hd 0 - ((dotProduct a 0 : ℝ) : EReal) = ⊤ :=
    top_unique (htop ▸ iInf_le _ 0)
  rw [dotProduct_zero, EReal.coe_zero, sub_zero, polyDiff_def] at h0
  rcases eq_or_ne p.numTerms 0 with hp0 | hp_ne
  · rw [TropPoly.evalEReal_eq_bot_iff.mpr hp0] at h0; exact bot_ne_top h0
  · rw [p.evalEReal_eq_coe_evalReal (Nat.pos_of_ne_zero hp_ne) 0, ← EReal.coe_sub] at h0
    exact EReal.coe_ne_top _ h0

/-- The candidate-slope set `newtonQuotientSet p d` equals `{a ∈ ℝ^n | ⊥ < monomialBound p d a}`
whenever `0 < d.numTerms`. -/
theorem newtonQuotientSet_eq_dom_monomialBound {n : ℕ} (p d : TropPoly n)
    (hd : 0 < d.numTerms) :
    newtonQuotientSet p d = {a : Fin n → ℝ | ⊥ < monomialBound p d a} := by
  ext a; rw [mem_newtonQuotientSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ha ↦ ?_, fun hlt j ↦ ?_⟩
  · have hp : 0 < p.numTerms :=
      TropPoly.newtonPolytope_nonempty_iff.mp ⟨a + d.slope ⟨0, hd⟩, ha ⟨0, hd⟩⟩
    choose β hβ_mem _ using fun j : Fin d.numTerms ↦
      TropPoly.exists_mem_extNewtonPolytope_of_mem_newtonPolytope (ha j)
    have hne_d : (Finset.univ : Finset (Fin d.numTerms)).Nonempty :=
      have : Nonempty (Fin d.numTerms) := Fin.pos_iff_nonempty.mp hd
      Finset.univ_nonempty
    let b : ℝ := Finset.univ.inf' hne_d fun j ↦ β j - d.intercept j
    have hb_le : ∀ x : Fin n → ℝ,
        ((dotProduct a x + b : ℝ) : WithBot ℝ) + d.eval x ≤ p.eval x := fun x ↦ by
      obtain ⟨j, hj⟩ := d.exists_term_eq_evalReal hd x
      rw [← d.coe_evalReal hd x, ← p.coe_evalReal hp x, ← WithBot.coe_add, WithBot.coe_le_coe,
        ← hj]
      have hbj : b ≤ β j - d.intercept j :=
        Finset.inf'_le (fun k ↦ β k - d.intercept k) (Finset.mem_univ j)
      have hp_aff := TropPoly.affine_le_eval_of_mem_extNewtonPolytope (hβ_mem j) x
      rw [← p.coe_evalReal hp x, WithBot.coe_le_coe, add_dotProduct] at hp_aff
      linarith
    rw [monomialBound_def]; exact (EReal.bot_lt_coe b).trans_le (le_sSup ⟨b, hb_le, rfl⟩)
  · rw [monomialBound_def, bot_lt_iff_ne_bot, Ne, sSup_eq_bot] at hlt; push Not at hlt
    obtain ⟨_, ⟨b, hb, rfl⟩, _⟩ := hlt
    have hpoly_le : ∀ x : Fin n → ℝ, ((TropPoly.monomial a b).add d).eval x ≤ p.eval x :=
      fun x ↦ by simpa using hb x
    have henf := (TropPoly.eval_le_iff_enf_le ((TropPoly.monomial a b).add d) p).mp hpoly_le
      (a + d.slope j)
    have hmem_add : a + d.slope j ∈ ((TropPoly.monomial a b).add d).newtonPolytope := by
      rw [TropPoly.newtonPolytope_add, TropPoly.newtonPolytope_monomial]
      exact ⟨a, Set.mem_singleton a, d.slope j, d.slope_mem_newtonPolytope j, rfl⟩
    have hne_bot : ((TropPoly.monomial a b).add d).enf (a + d.slope j) ≠ ⊥ :=
      mt TropPoly.enf_eq_bot_iff.mp (not_not.mpr hmem_add)
    exact Classical.byContradiction fun hnot ↦
      hne_bot (le_bot_iff.mp ((TropPoly.enf_eq_bot_iff.mpr hnot) ▸ henf))

/-- The candidate-slope set `newtonQuotientSet p d` coincides with
`Convex.effectiveDomain (monomialBound p d)` whenever `0 < d.numTerms`. -/
theorem newtonQuotientSet_eq_effectiveDomain_monomialBound {n : ℕ} (p d : TropPoly n)
    (hd : 0 < d.numTerms) :
    newtonQuotientSet p d = Convex.effectiveDomain (monomialBound p d) := by
  rw [newtonQuotientSet_eq_dom_monomialBound p d hd]
  ext a; rw [Set.mem_ofPred_eq, Convex.mem_effectiveDomain_iff]
  exact ⟨fun h ↦ ⟨ne_of_gt h, monomialBound_ne_top p d hd a⟩, fun h ↦ bot_lt_iff_ne_bot.mpr h.1⟩

/-- When `0 < d.numTerms`, `quotientPoly p d` has positive term count if and only if
`newtonQuotientSet p d` is nonempty. -/
theorem quotientPoly_pos_iff_newtonQuotientSet_nonempty {n : ℕ} {p d : TropPoly n}
    (hd : 0 < d.numTerms) :
    0 < (quotientPoly p d).numTerms ↔ (newtonQuotientSet p d).Nonempty := by
  rw [newtonQuotientSet_eq_dom_monomialBound p d hd]
  refine ⟨fun hq ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · have hne : (quotientPoly p d).evalEReal 0 ≠ ⊥ := mt TropPoly.evalEReal_eq_bot_iff.mp hq.ne'
    rw [quotientPoly_evalEReal_eq_iSup_monomialBound p d hd 0, Ne, iSup_eq_bot] at hne
    push Not at hne; obtain ⟨a, ha⟩ := hne
    rw [dotProduct_zero, EReal.coe_zero, zero_add] at ha
    exact ⟨a, bot_lt_iff_ne_bot.mpr ha⟩
  · refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hbot : (quotientPoly p d).evalEReal 0 = ⊥ := TropPoly.evalEReal_eq_bot_iff.mpr h0
    rw [quotientPoly_evalEReal_eq_iSup_monomialBound p d hd 0] at hbot
    have hle : (((dotProduct a 0 : ℝ) : EReal) + monomialBound p d a) ≤ ⊥ :=
      hbot ▸ le_iSup (fun c : Fin n → ℝ ↦ ((dotProduct c 0 : ℝ) : EReal) + monomialBound p d c) a
    rw [dotProduct_zero, EReal.coe_zero, zero_add, le_bot_iff] at hle
    exact (ne_of_gt ha) hle

/-- When `0 < d.numTerms`, tropical division of `p` by `d` is nontrivial if and only if
`newtonQuotientSet p d` is nonempty. -/
theorem isNontrivialDivision_iff_newtonQuotientSet_nonempty {n : ℕ} {p d : TropPoly n}
    (hd : 0 < d.numTerms) :
    IsNontrivialDivision p d ↔ (newtonQuotientSet p d).Nonempty :=
  (isNontrivialDivision_iff_quotientPoly_pos hd).trans
    (quotientPoly_pos_iff_newtonQuotientSet_nonempty hd)

/-- Every slope vector of any tropical quotient `q` of `p` divided by `d` belongs to
`newtonQuotientSet p d`. -/
theorem slope_mem_newtonQuotientSet_of_isQuotient {n : ℕ} {p d q : TropPoly n}
    (hq : IsQuotient p d q) (i : Fin q.numTerms) :
    q.slope i ∈ newtonQuotientSet p d := by
  rcases eq_or_ne d.numTerms 0 with hd0 | hd_ne
  · rw [mem_newtonQuotientSet_iff]; intro j
    exact absurd (j.2.trans_eq hd0) (Nat.not_lt_zero j.1)
  · have hd : 0 < d.numTerms := Nat.pos_of_ne_zero hd_ne
    rw [newtonQuotientSet_eq_dom_monomialBound p d hd, Set.mem_ofPred_eq, monomialBound_def]
    refine (EReal.bot_lt_coe (q.intercept i)).trans_le (le_sSup ⟨q.intercept i, fun x ↦ ?_, rfl⟩)
    exact (add_le_add_left (q.term_le_eval i x) (d.eval x)).trans ((isQuotient_iff.mp hq).1 x)

/-- Every slope vector of `quotientPoly p d` belongs to `newtonQuotientSet p d` when
`0 < d.numTerms`. -/
theorem quotientPoly_slope_mem_newtonQuotientSet {n : ℕ} (p d : TropPoly n)
    (hd : 0 < d.numTerms) (i : Fin (quotientPoly p d).numTerms) :
    (quotientPoly p d).slope i ∈ newtonQuotientSet p d :=
  slope_mem_newtonQuotientSet_of_isQuotient (quotientPoly_isQuotient p d hd) i

/-- One-dimensional tropical polynomials `p, d : TropPoly 1` with positive term counts whose
division is nontrivial yet not effective (`r(x) = p(x)` for all `x ∈ ℝ`). -/
theorem exists_nontrivial_not_effective :
    ∃ p d : TropPoly 1, 0 < p.numTerms ∧ 0 < d.numTerms ∧
      IsNontrivialDivision p d ∧ ¬ IsEffectiveDivision p d := by
  let p : TropPoly 1 := ⟨2, ![![-2], ![2]], ![0, 0]⟩
  let d : TropPoly 1 := ⟨3, ![![-1], ![0], ![1]], ![0, 1, 0]⟩
  have hp : 0 < p.numTerms := Nat.zero_lt_succ _
  have hd : 0 < d.numTerms := Nat.zero_lt_succ _
  have hp_icc : ∀ i : Fin p.numTerms, -2 ≤ p.slope i 0 ∧ p.slope i 0 ≤ 2 := fun i ↦ by
    fin_cases i <;> simp [p]
  refine ⟨p, d, hp, hd, (isNontrivialDivision_iff_quotientPoly_pos hd).mpr ?_, ?_⟩
  · let q' : TropPoly 1 := TropPoly.monomial ![-1] (-1)
    have hq'_le : ∀ v : Fin 1 → ℝ, q'.eval v + d.eval v ≤ p.eval v := fun v ↦ by
      let x := v 0; rw [eq_vec1 v, TropPoly.eval_monomial, ← d.coe_evalReal hd ![x],
        ← p.coe_evalReal hp ![x], ← WithBot.coe_add, WithBot.coe_le_coe]
      obtain ⟨j, hj⟩ := d.exists_term_eq_evalReal hd ![x]; rw [← hj]
      have hp0 := term_val_le_evalReal p hp 0 ![x] (-2 * x) (by simp [p])
      have hp1 := term_val_le_evalReal p hp 1 ![x] (2 * x) (by simp [p])
      rcases le_total x 0 with hx | hx <;> fin_cases j <;> simp [d] <;> linarith
    have h0 := le_eval_quotientPoly_of_add_le hd hq'_le 0
    rw [TropPoly.eval_monomial] at h0
    have hlt : ⊥ < (quotientPoly p d).eval 0 := (WithBot.bot_lt_coe _).trans_le h0
    exact Nat.pos_of_ne_zero fun hbot ↦ (ne_of_gt hlt) (TropPoly.eval_eq_bot_iff.mpr hbot)
  · rw [isEffectiveDivision_iff_remainderPoly_ne hd]; push Not
    let q := quotientPoly p d
    have hq_ub : ∀ x : ℝ, (x = 1 ∨ x = -1) → d.eval ![x] + q.eval ![x] < p.eval ![x] := by
      intro x hx
      rcases eq_or_ne q.numTerms 0 with hq0 | hq_ne
      · rw [TropPoly.eval_eq_bot_iff.mpr hq0, WithBot.add_bot, ← p.coe_evalReal hp ![x]]
        exact WithBot.bot_lt_coe _
      · have hq_pos : 0 < q.numTerms := Nat.pos_of_ne_zero hq_ne
        have hq_le0 : q.evalReal hq_pos ![x] ≤ 0 := by
          refine (evalReal_le_iff q hq_pos ![x] 0).mpr fun k ↦ ?_
          have hmem := mem_newtonQuotientSet_iff.mp
            (quotientPoly_slope_mem_newtonQuotientSet p d hd k)
          have hlo := (mem_Icc_of_mem_newtonPolytope_1d hp_icc (hmem 0)).1
          have hhi := (mem_Icc_of_mem_newtonPolytope_1d hp_icc (hmem 2)).2
          have hd0s : d.slope 0 0 = -1 := rfl
          have hd2s : d.slope 2 0 = 1 := rfl
          rw [Pi.add_apply, hd0s] at hlo; rw [Pi.add_apply, hd2s] at hhi
          have hb : q.intercept k ≤ -1 := by
            have h0 := eval_quotientPoly_add_le p d hd ![0]
            rw [← q.coe_evalReal hq_pos ![0], ← d.coe_evalReal hd ![0],
              ← p.coe_evalReal hp ![0], ← WithBot.coe_add, WithBot.coe_le_coe] at h0
            have hk0 := q.term_le_evalReal hq_pos k ![0]
            have hd0 := term_val_le_evalReal d hd 1 ![0] 1 (by simp [d])
            have hp0 := (evalReal_le_iff p hp ![0] 0).mpr fun i ↦ by fin_cases i <;> simp [p]
            have hdot0 : dotProduct (q.slope k) ![0] = 0 := by simp [dotProduct]
            linarith
          have hdot : dotProduct (q.slope k) ![x] = q.slope k 0 * x := by simp [dotProduct]
          rw [hdot]; rcases hx with rfl | rfl <;> linarith
        rw [← d.coe_evalReal hd ![x], ← q.coe_evalReal hq_pos ![x], ← p.coe_evalReal hp ![x],
          ← WithBot.coe_add, WithBot.coe_lt_coe]
        rcases hx with rfl | rfl
        · have hd1 := (evalReal_le_iff d hd ![1] 1).mpr fun j ↦ by fin_cases j <;> simp [d]
          linarith [term_val_le_evalReal p hp 1 ![1] 2 (by simp [p])]
        · have hd1 := (evalReal_le_iff d hd ![-1] 1).mpr fun j ↦ by fin_cases j <;> simp [d]
          linarith [term_val_le_evalReal p hp 0 ![-1] 2 (by simp [p])]
    have hr_pair : IsRemainder p d q p := by
      rw [isRemainder_iff]
      refine ⟨fun v ↦ sup_eq_right.mpr (eval_quotientPoly_add_le p d hd v), fun r' hr' v ↦ ?_⟩
      rw [TropPoly.eval_def]; refine Finset.sup_le fun i _ ↦ ?_
      fin_cases i
      · have hpeq : p.evalReal hp ![-1] = dotProduct (p.slope 0) ![-1] + p.intercept 0 :=
          le_antisymm ((evalReal_le_iff p hp ![-1] _).mpr fun k ↦ by fin_cases k <;> simp [p])
            (p.term_le_evalReal hp 0 ![-1])
        exact term_le_of_sup_eq_of_lt hp hd 0 hpeq (hq_ub (-1) (Or.inr rfl)) hr' v
      · have hpeq : p.evalReal hp ![1] = dotProduct (p.slope 1) ![1] + p.intercept 1 :=
          le_antisymm ((evalReal_le_iff p hp ![1] _).mpr fun k ↦ by fin_cases k <;> simp [p])
            (p.term_le_evalReal hp 1 ![1])
        exact term_le_of_sup_eq_of_lt hp hd 1 hpeq (hq_ub 1 (Or.inl rfl)) hr' v
    exact fun x ↦ (remainderPoly_isRemainder p d hd).eval_eq hr_pair x

/-! ### 3. Idempotence of Remainder Division, Converse Failure, and Galois Closure -/

/-- If `(q, r)` is a division pair for `p` divided by `d` and `(q̄, r̄)` is a division pair for
`r` divided by `d`, then `r̄` evaluates identically to `r`. -/
theorem IsDivisionPair.eval_remainder_div_eq {n : ℕ} {p d q r q_bar r_bar : TropPoly n}
    (hpd : IsDivisionPair p d q r) (hrd : IsDivisionPair r d q_bar r_bar) (x : Fin n → ℝ) :
    r_bar.eval x = r.eval x := by
  obtain ⟨hq, hr⟩ := isDivisionPair_iff.mp hpd
  obtain ⟨_, hr_bar⟩ := isDivisionPair_iff.mp hrd
  rw [isQuotient_iff] at hq; rw [isRemainder_iff] at hr hr_bar
  have hr_bar_le : ∀ y, r_bar.eval y ≤ r.eval y := fun y ↦ le_sup_right.trans_eq (hr_bar.1 y)
  have hcomb : ∀ y, (((q.sup q_bar).eval y + d.eval y) ⊔ r_bar.eval y) = p.eval y := fun y ↦ by
    rw [TropPoly.eval_sup, add_sup_distrib_withBot, sup_assoc, hr_bar.1 y, hr.1 y]
  have hq_sup_eq : ∀ y, (q.sup q_bar).eval y = q.eval y := fun y ↦
    le_antisymm (hq.2 (q.sup q_bar) (fun z ↦ le_sup_left.trans_eq (hcomb z)) y)
      (by rw [TropPoly.eval_sup]; exact le_sup_left)
  exact le_antisymm (hr_bar_le x)
    (hr.2 r_bar (fun y ↦ by rw [← hq_sup_eq y]; exact hcomb y) x)

/-- If `(q, r)` is a division pair for `p` divided by `d`, then the tropical division of `r` by
`d` is not effective. -/
theorem IsDivisionPair.not_isEffectiveDivision_remainder {n : ℕ} {p d q r : TropPoly n}
    (hpd : IsDivisionPair p d q r) : ¬ IsEffectiveDivision r d := by
  rw [isEffectiveDivision_iff]
  rintro ⟨q_bar, r_bar, hrd, x, hne⟩
  exact hne (hpd.eval_remainder_div_eq hrd x)

/-- Dividing the canonical remainder `remainderPoly p d` again by `d` is never effective and
leaves the remainder pointwise unchanged. -/
theorem remainder_div_not_effective {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms) :
    ¬ IsEffectiveDivision (remainderPoly p d) d ∧
      ∀ x : Fin n → ℝ,
        (remainderPoly (remainderPoly p d) d).eval x = (remainderPoly p d).eval x := by
  have hpd := isDivisionPair_quotientPoly_remainderPoly p d hd
  have hrd := isDivisionPair_quotientPoly_remainderPoly (remainderPoly p d) d hd
  exact ⟨hpd.not_isEffectiveDivision_remainder, hpd.eval_remainder_div_eq hrd⟩

/-- Galois closure lower bound: dividing `p` by `quotientPoly p d` always dominates `d`. -/
theorem eval_le_quotientPoly_quotientPoly {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms)
    (hq : 0 < (quotientPoly p d).numTerms) (x : Fin n → ℝ) :
    d.eval x ≤ (quotientPoly p (quotientPoly p d)).eval x :=
  le_eval_quotientPoly_of_add_le hq
    (fun y ↦ by rw [add_comm]; exact eval_quotientPoly_add_le p d hd y) x

/-- Galois closure upper bound on remainders: dividing `p` by `quotientPoly p d` yields a
remainder bounded above by `remainderPoly p d`. -/
theorem eval_remainderPoly_quotientPoly_le {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms)
    (hq : 0 < (quotientPoly p d).numTerms) (x : Fin n → ℝ) :
    (remainderPoly p (quotientPoly p d)).eval x ≤ (remainderPoly p d).eval x := by
  refine eval_remainderPoly_le_of_sup_eq hq (fun y ↦ le_antisymm
    (sup_le (eval_quotientPoly_add_le p (quotientPoly p d) hq y)
      (eval_remainderPoly_le p d hd y)) ?_) x
  calc p.eval y
      = (d.eval y + (quotientPoly p d).eval y) ⊔ (remainderPoly p d).eval y := by
        rw [add_comm, eval_quotientPoly_add_sup_eval_remainderPoly p d hd y]
    _ ≤ ((quotientPoly p (quotientPoly p d)).eval y + (quotientPoly p d).eval y) ⊔
          (remainderPoly p d).eval y :=
        sup_le_sup_right
          (add_le_add_left (eval_le_quotientPoly_quotientPoly p d hd hq y) _) _

/-- Galois triple-quotient identity `Q(p, Q(p, Q(p, d))) = Q(p, d)`. -/
theorem quotientPoly_quotientPoly_quotientPoly {n : ℕ} (p d : TropPoly n) (hd : 0 < d.numTerms)
    (hq : 0 < (quotientPoly p d).numTerms) (x : Fin n → ℝ) :
    (quotientPoly p (quotientPoly p (quotientPoly p d))).eval x = (quotientPoly p d).eval x := by
  let q := quotientPoly p d
  let d_hat := quotientPoly p q
  have hd_hat : 0 < d_hat.numTerms := by
    have h0 := (WithBot.bot_lt_coe (d.evalReal hd 0)).trans_le
      ((d.coe_evalReal hd 0).trans_le (eval_le_quotientPoly_quotientPoly p d hd hq 0))
    exact Nat.pos_of_ne_zero fun hz ↦ (ne_of_gt h0) (TropPoly.eval_eq_bot_iff.mpr hz)
  refine le_antisymm (le_eval_quotientPoly_of_add_le hd (fun y ↦ ?_) x)
    (eval_le_quotientPoly_quotientPoly p q hq hd_hat x)
  exact (add_le_add_right (eval_le_quotientPoly_quotientPoly p d hd hq y) _).trans
    (eval_quotientPoly_add_le p d_hat hd_hat y)

/-- Exact-division symmetry: when `q + d = p` pointwise and `0 < q.numTerms`, `(d, ⊥)` is a
quotient–remainder pair for `p` divided by `q`. -/
theorem divisionPair_swap_of_exact {n : ℕ} {p d q : TropPoly n} (hq_pos : 0 < q.numTerms)
    (hexact : ∀ x : Fin n → ℝ, q.eval x + d.eval x = p.eval x) :
    IsDivisionPair p q d (TropPoly.bot n) := by
  rw [isDivisionPair_iff, isQuotient_iff, isRemainder_iff]
  refine ⟨⟨fun x ↦ by rw [add_comm, hexact x], fun d' hd' x ↦ ?_⟩,
    ⟨fun x ↦ by rw [add_comm, hexact x, TropPoly.eval_bot, sup_bot_eq], fun _ _ _ ↦ by simp⟩⟩
  have h := (hd' x).trans_eq (by rw [← hexact x, add_comm])
  rw [← q.coe_evalReal hq_pos x] at h
  exact withBot_le_of_add_le_add_right h

/-- Exact-division symmetry phrased directly on `IsDivisionPair p d q (TropPoly.bot n)`. -/
theorem IsDivisionPair.swap_of_bot_remainder {n : ℕ} {p d q : TropPoly n}
    (hpair : IsDivisionPair p d q (TropPoly.bot n)) (hq_pos : 0 < q.numTerms) :
    IsDivisionPair p q d (TropPoly.bot n) :=
  divisionPair_swap_of_exact hq_pos fun x ↦ by
    have h := (isRemainder_iff.mp (isDivisionPair_iff.mp hpair).2).1 x
    rwa [TropPoly.eval_bot, sup_bot_eq] at h

/-- Dividend `p(x) = max(3x, -3x)` showing that non-effectiveness of `r` divided by `d` does not
suffice for `(q, r)` to be a tropical division pair. -/
@[expose] def rem2_p : TropPoly 1 := ⟨2, ![![3], ![-3]], ![0, 0]⟩

/-- Divisor `d(x) = max(2x, -2x)` paired with `rem2_p`. -/
@[expose] def rem2_d : TropPoly 1 := ⟨2, ![![2], ![-2]], ![0, 0]⟩

/-- Candidate quotient `q̄(x) = max(0, x)` satisfying `(q̄ + d) ∨ r̄ = p` but failing maximality.
-/
@[expose] def rem2_q : TropPoly 1 := ⟨2, ![![0], ![1]], ![0, 0]⟩

/-- Candidate remainder `r̄(x) = max(0, -3x)` whose division by `rem2_d` is trivial. -/
@[expose] def rem2_r : TropPoly 1 := ⟨2, ![![0], ![-3]], ![0, 0]⟩

/-- Explicit one-dimensional example `p(x) = max(3x, -3x)`, `d(x) = max(2x, -2x)`,
`q̄(x) = max(0, x)`, `r̄(x) = max(0, -3x)` satisfying `(q̄ + d) ∨ r̄ = p` and trivial (hence
non-effective) division of `r̄` by `d`, while `(q̄, r̄)` is not a quotient–remainder pair. -/
theorem remark2_converse_counterexample :
    (∀ x : Fin 1 → ℝ, (rem2_q.eval x + rem2_d.eval x) ⊔ rem2_r.eval x = rem2_p.eval x) ∧
      ¬ IsNontrivialDivision rem2_r rem2_d ∧
      ¬ IsEffectiveDivision rem2_r rem2_d ∧
      ¬ IsDivisionPair rem2_p rem2_d rem2_q rem2_r := by
  have hp : 0 < rem2_p.numTerms := Nat.zero_lt_succ _
  have hd : 0 < rem2_d.numTerms := Nat.zero_lt_succ _
  have hq : 0 < rem2_q.numTerms := Nat.zero_lt_succ _
  have hr : 0 < rem2_r.numTerms := Nat.zero_lt_succ _
  have hrem_eq : ∀ v : Fin 1 → ℝ,
      (rem2_q.eval v + rem2_d.eval v) ⊔ rem2_r.eval v = rem2_p.eval v := fun v ↦ by
    let x := v 0; rw [eq_vec1 v]
    rw [← rem2_q.coe_evalReal hq ![x], ← rem2_d.coe_evalReal hd ![x],
      ← rem2_r.coe_evalReal hr ![x], ← rem2_p.coe_evalReal hp ![x], ← WithBot.coe_add,
      ← WithBot.coe_max, WithBot.coe_inj]
    have hp0 := term_val_le_evalReal rem2_p hp (0 : Fin 2) ![x] (3 * x) (by simp [rem2_p])
    have hp1 := term_val_le_evalReal rem2_p hp (1 : Fin 2) ![x] (-3 * x) (by simp [rem2_p])
    refine le_antisymm (max_le ?_ ?_) ?_
    · obtain ⟨k, hk⟩ := rem2_q.exists_term_eq_evalReal hq ![x]
      obtain ⟨j, hj⟩ := rem2_d.exists_term_eq_evalReal hd ![x]; rw [← hk, ← hj]
      rcases le_total 0 x with hx | hx <;>
        fin_cases k <;> fin_cases j <;> simp [rem2_q, rem2_d] <;> linarith
    · obtain ⟨m, hm⟩ := rem2_r.exists_term_eq_evalReal hr ![x]; rw [← hm]
      rcases le_total 0 x with hx | hx <;> fin_cases m <;> simp [rem2_r] <;> linarith
    · obtain ⟨i, hi⟩ := rem2_p.exists_term_eq_evalReal hp ![x]; rw [← hi]
      have hq1 := term_val_le_evalReal rem2_q hq (1 : Fin 2) ![x] x (by simp [rem2_q])
      have hd0 := term_val_le_evalReal rem2_d hd (0 : Fin 2) ![x] (2 * x) (by simp [rem2_d])
      have hr1 := term_val_le_evalReal rem2_r hr (1 : Fin 2) ![x] (-3 * x) (by simp [rem2_r])
      fin_cases i
      · exact le_max_of_le_left (by simp [rem2_p]; linarith)
      · exact le_max_of_le_right (by simp [rem2_p]; linarith)
  have hnot_nt : ¬ IsNontrivialDivision rem2_r rem2_d := by
    rw [isNontrivialDivision_iff_newtonQuotientSet_nonempty hd]; rintro ⟨c, hc⟩
    have hr_icc : ∀ i : Fin rem2_r.numTerms, -3 ≤ rem2_r.slope i 0 ∧ rem2_r.slope i 0 ≤ 0 :=
      fun i ↦ by fin_cases i <;> simp [rem2_r]
    have hmem := mem_newtonQuotientSet_iff.mp hc
    have hhi := (mem_Icc_of_mem_newtonPolytope_1d hr_icc (hmem (0 : Fin 2))).2
    have hlo := (mem_Icc_of_mem_newtonPolytope_1d hr_icc (hmem (1 : Fin 2))).1
    have hd0s : rem2_d.slope (0 : Fin 2) 0 = 2 := rfl
    have hd1s : rem2_d.slope (1 : Fin 2) 0 = -2 := rfl
    rw [Pi.add_apply, hd0s] at hhi; rw [Pi.add_apply, hd1s] at hlo; linarith
  refine ⟨hrem_eq, hnot_nt, fun heff ↦ hnot_nt heff.isNontrivialDivision, fun hpair ↦ ?_⟩
  let q' : TropPoly 1 := TropPoly.monomial ![-1] 0
  have hq'_le : ∀ v : Fin 1 → ℝ, q'.eval v + rem2_d.eval v ≤ rem2_p.eval v := fun v ↦ by
    let x := v 0; rw [eq_vec1 v, TropPoly.eval_monomial, ← rem2_d.coe_evalReal hd ![x],
      ← rem2_p.coe_evalReal hp ![x], ← WithBot.coe_add, WithBot.coe_le_coe]
    obtain ⟨j, hj⟩ := rem2_d.exists_term_eq_evalReal hd ![x]; rw [← hj]
    have hp0 := term_val_le_evalReal rem2_p hp (0 : Fin 2) ![x] (3 * x) (by simp [rem2_p])
    have hp1 := term_val_le_evalReal rem2_p hp (1 : Fin 2) ![x] (-3 * x) (by simp [rem2_p])
    rcases le_total 0 x with hx | hx <;> fin_cases j <;> simp [rem2_d] <;> linarith
  have hmax := (isQuotient_iff.mp (isDivisionPair_iff.mp hpair).1).2 q' hq'_le ![-1]
  rw [TropPoly.eval_monomial, ← rem2_q.coe_evalReal hq ![-1], WithBot.coe_le_coe] at hmax
  have hq_ub := (evalReal_le_iff rem2_q hq ![-1] 0).mpr fun i ↦ by fin_cases i <;> simp [rem2_q]
  have hmon : dotProduct ![-1] ![-1] + (0 : ℝ) = 1 := by simp
  rw [hmon] at hmax; linarith

/-- One-dimensional counterexample `p(x) = max(0, x)`, `d(x) = max(0, x - 1)` where division of
`p` by `d` is effective (`q(x) = 0`, `r(x) = x`), yet dividing `p` by `q = quotientPoly p d`
yields quotient `p ≠ d` and remainder `⊥ ≠ r`. -/
theorem counterexample_effectiveProp_b :
    ∃ p d : TropPoly 1, 0 < p.numTerms ∧ 0 < d.numTerms ∧ IsEffectiveDivision p d ∧
      0 < (quotientPoly p d).numTerms ∧
      ¬ IsDivisionPair p (quotientPoly p d) d (remainderPoly p d) ∧
      (∃ x : Fin 1 → ℝ, (quotientPoly p (quotientPoly p d)).eval x ≠ d.eval x) ∧
      (∃ x : Fin 1 → ℝ,
        (remainderPoly p (quotientPoly p d)).eval x ≠ (remainderPoly p d).eval x) := by
  let p : TropPoly 1 := ⟨2, ![![0], ![1]], ![0, 0]⟩
  let d : TropPoly 1 := ⟨2, ![![0], ![1]], ![0, -1]⟩
  have hp : 0 < p.numTerms := Nat.zero_lt_succ _
  have hd : 0 < d.numTerms := Nat.zero_lt_succ _
  have hp_icc : ∀ i : Fin p.numTerms, 0 ≤ p.slope i 0 ∧ p.slope i 0 ≤ 1 := fun i ↦ by
    fin_cases i <;> simp [p]
  have hz_le : ∀ v : Fin 1 → ℝ, (TropPoly.zeroConst 1).eval v + d.eval v ≤ p.eval v := fun v ↦ by
    let x := v 0; rw [eq_vec1 v, TropPoly.eval_zeroConst, ← d.coe_evalReal hd ![x],
      ← p.coe_evalReal hp ![x], ← WithBot.coe_add, WithBot.coe_le_coe, zero_add]
    obtain ⟨j, hj⟩ := d.exists_term_eq_evalReal hd ![x]; rw [← hj]
    have hp0 := term_val_le_evalReal p hp 0 ![x] 0 (by simp [p])
    have hp1 := term_val_le_evalReal p hp 1 ![x] x (by simp [p])
    fin_cases j <;> simp [d] <;> linarith
  have hq_pos : 0 < (quotientPoly p d).numTerms := Nat.pos_of_ne_zero fun h0 ↦ by
    have hle := le_eval_quotientPoly_of_add_le hd hz_le 0
    rw [TropPoly.eval_zeroConst, TropPoly.eval_eq_bot_iff.mpr h0, le_bot_iff] at hle
    exact WithBot.coe_ne_bot hle
  have hq_slope0 : ∀ k : Fin (quotientPoly p d).numTerms, (quotientPoly p d).slope k 0 = 0 := by
    intro k
    have hmem := mem_newtonQuotientSet_iff.mp (quotientPoly_slope_mem_newtonQuotientSet p d hd k)
    have hlo := (mem_Icc_of_mem_newtonPolytope_1d hp_icc (hmem 0)).1
    have hhi := (mem_Icc_of_mem_newtonPolytope_1d hp_icc (hmem 1)).2
    have hd0s : d.slope 0 0 = 0 := rfl
    have hd1s : d.slope 1 0 = 1 := rfl
    rw [Pi.add_apply, hd0s] at hlo; rw [Pi.add_apply, hd1s] at hhi; linarith
  have hq_const : ∀ v : Fin 1 → ℝ, (quotientPoly p d).eval v = (quotientPoly p d).eval ![0] := by
    intro v; rw [TropPoly.eval_def, TropPoly.eval_def]
    exact congrArg (Finset.univ.sup ·) (funext fun k ↦ by simp [dotProduct, hq_slope0 k])
  have hq_eval : ∀ v : Fin 1 → ℝ, (quotientPoly p d).eval v = ((0 : ℝ) : WithBot ℝ) := fun v ↦ by
    rw [hq_const v]
    refine le_antisymm ?_ (by simpa using le_eval_quotientPoly_of_add_le hd hz_le ![0])
    have h0 := eval_quotientPoly_add_le p d hd ![0]
    rw [← (quotientPoly p d).coe_evalReal hq_pos ![0], ← d.coe_evalReal hd ![0],
      ← p.coe_evalReal hp ![0], ← WithBot.coe_add, WithBot.coe_le_coe] at h0
    rw [← (quotientPoly p d).coe_evalReal hq_pos ![0], WithBot.coe_le_coe]
    have hd0 := term_val_le_evalReal d hd 0 ![0] 0 (by simp [d])
    have hp0 := (evalReal_le_iff p hp ![0] 0).mpr fun i ↦ by fin_cases i <;> simp [p]
    linarith
  have hr_le_lin : ∀ v : Fin 1 → ℝ,
      (remainderPoly p d).eval v ≤ (TropPoly.monomial ![1] 0).eval v :=
    eval_remainderPoly_le_of_sup_eq hd fun v ↦ by
      let x := v 0; rw [eq_vec1 v, hq_eval ![x], TropPoly.eval_monomial,
        ← d.coe_evalReal hd ![x], ← p.coe_evalReal hp ![x], ← WithBot.coe_add, zero_add,
        ← WithBot.coe_max, WithBot.coe_inj]
      have hdot : dotProduct ![1] ![x] + (0 : ℝ) = x := by simp
      rw [hdot]
      rcases le_total x 0 with hx | hx
      · have hd0 := le_antisymm ((evalReal_le_iff d hd ![x] 0).mpr fun j ↦ by
            fin_cases j <;> simp [d]; linarith)
          (term_val_le_evalReal d hd 0 ![x] 0 (by simp [d]))
        have hp0 := le_antisymm ((evalReal_le_iff p hp ![x] 0).mpr fun i ↦ by
            fin_cases i <;> simp [p]; linarith)
          (term_val_le_evalReal p hp 0 ![x] 0 (by simp [p]))
        rw [hd0, hp0, max_eq_left hx]
      · have hd_le := (evalReal_le_iff d hd ![x] x).mpr fun j ↦ by
          fin_cases j <;> simp [d, hx]
        have hp1 := le_antisymm ((evalReal_le_iff p hp ![x] x).mpr fun i ↦ by
            fin_cases i <;> simp [p]; linarith)
          (term_val_le_evalReal p hp 1 ![x] x (by simp [p]))
        rw [hp1, max_eq_right hd_le]
  have heff : IsEffectiveDivision p d := by
    rw [isEffectiveDivision_iff_remainderPoly_ne hd]; refine ⟨![-1], fun heq ↦ ?_⟩
    have hle := heq ▸ hr_le_lin ![-1]
    rw [TropPoly.eval_monomial, ← p.coe_evalReal hp ![-1], WithBot.coe_le_coe] at hle
    have hp0 := term_val_le_evalReal p hp 0 ![-1] 0 (by simp [p])
    have hdot : dotProduct ![1] ![-1] + (0 : ℝ) = -1 := by simp
    linarith
  have hp_pair_pq : IsDivisionPair p (quotientPoly p d) p (TropPoly.bot 1) :=
    divisionPair_swap_of_exact hq_pos fun v ↦ by rw [hq_eval v, add_comm, add_coe_zero_withBot]
  have hneq_q : (quotientPoly p (quotientPoly p d)).eval ![1] ≠ d.eval ![1] := by
    rw [← (isDivisionPair_iff.mp hp_pair_pq).1.eval_eq_quotientPoly hq_pos ![1],
      ← p.coe_evalReal hp ![1], ← d.coe_evalReal hd ![1]]
    have hp1 := le_antisymm
      ((evalReal_le_iff p hp ![1] 1).mpr fun i ↦ by fin_cases i <;> simp [p])
      (term_val_le_evalReal p hp 1 ![1] 1 (by simp [p]))
    have hd1 := le_antisymm
      ((evalReal_le_iff d hd ![1] 0).mpr fun j ↦ by fin_cases j <;> simp [d])
      (term_val_le_evalReal d hd 0 ![1] 0 (by simp [d]))
    rw [hp1, hd1]; exact mt WithBot.coe_inj.mp one_ne_zero
  have hneq_r : (remainderPoly p (quotientPoly p d)).eval ![1 / 2] ≠
      (remainderPoly p d).eval ![1 / 2] := by
    rw [← hp_pair_pq.eval_eq_remainderPoly hq_pos ![1 / 2], TropPoly.eval_bot]
    intro hbot
    have hsup := eval_quotientPoly_add_sup_eval_remainderPoly p d hd ![1 / 2]
    rw [← hbot, sup_bot_eq, hq_eval ![1 / 2], ← d.coe_evalReal hd ![1 / 2],
      ← p.coe_evalReal hp ![1 / 2], ← WithBot.coe_add, zero_add, WithBot.coe_inj] at hsup
    have hd_h := (evalReal_le_iff d hd ![1 / 2] 0).mpr fun j ↦ by
      fin_cases j <;> simp [d]; norm_num
    have hp_h := term_val_le_evalReal p hp 1 ![1 / 2] (1 / 2) (by simp [p])
    linarith
  exact ⟨p, d, hp, hd, heff, hq_pos,
    fun hpair ↦ hneq_q ((isDivisionPair_iff.mp hpair).1.eval_eq_quotientPoly hq_pos ![1]).symm,
    ⟨![1], hneq_q⟩, ⟨![1 / 2], hneq_r⟩⟩

/-- Dual quotient `d̂(x) = max(x, 1.5x, 2x - 1)` arising when dividing `ex1_p` by `ex1_q`. -/
@[expose] noncomputable def ex1_dual_d : TropPoly 1 :=
  ⟨3, ![![1], ![3 / 2], ![2]], ![0, 0, -1]⟩

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i :=
  fun i ↦ by fin_cases i <;> assumption

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i :=
  fun i ↦ by fin_cases i <;> assumption

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i :=
  fun i ↦ by fin_cases i <;> assumption

private lemma ex1_dual_add_eq (v : Fin 1 → ℝ) :
    ex1_dual_d.eval v + ex1_q.eval v = ex1_p.eval v := by
  have hp : 0 < ex1_p.numTerms := Nat.zero_lt_succ _
  have hq : 0 < ex1_q.numTerms := Nat.zero_lt_succ _
  have hdd : 0 < ex1_dual_d.numTerms := Nat.zero_lt_succ _
  let x := v 0; rw [eq_vec1 v]
  rw [← ex1_dual_d.coe_evalReal hdd ![x], ← ex1_q.coe_evalReal hq ![x],
    ← ex1_p.coe_evalReal hp ![x], ← WithBot.coe_add, WithBot.coe_inj]
  have hp0 := term_val_le_evalReal ex1_p hp (0 : Fin 4) ![x] (-2 * x - 1)
    (by change (-2 : ℝ) * x + 0 + -1 = _; ring)
  have hp1 := term_val_le_evalReal ex1_p hp (1 : Fin 4) ![x] 1
    (by change (0 : ℝ) * x + 0 + 1 = _; ring)
  have hp2 := term_val_le_evalReal ex1_p hp (2 : Fin 4) ![x] (x + 1)
    (by change (1 : ℝ) * x + 0 + 1 = _; ring)
  have hp3 := term_val_le_evalReal ex1_p hp (3 : Fin 4) ![x] (3 * x - 3)
    (by change (3 : ℝ) * x + 0 + -3 = _; ring)
  have hq0 := term_val_le_evalReal ex1_q hq (0 : Fin 4) ![x] (-3 * x - 1)
    (by change (-3 : ℝ) * x + 0 + -1 = _; ring)
  have hq1 := term_val_le_evalReal ex1_q hq (1 : Fin 4) ![x] (1 - x)
    (by change (-1 : ℝ) * x + 0 + 1 = _; ring)
  have hq2 := term_val_le_evalReal ex1_q hq (2 : Fin 4) ![x] (-1 / 2 * x + 1)
    (by change (-1 / 2 : ℝ) * x + 0 + 1 = _; ring)
  have hq3 := term_val_le_evalReal ex1_q hq (3 : Fin 4) ![x] (x - 2)
    (by change (1 : ℝ) * x + 0 + -2 = _; ring)
  have hd0 := term_val_le_evalReal ex1_dual_d hdd (0 : Fin 3) ![x] x
    (by change (1 : ℝ) * x + 0 + 0 = _; ring)
  have hd1 := term_val_le_evalReal ex1_dual_d hdd (1 : Fin 3) ![x] (3 / 2 * x)
    (by change (3 / 2 : ℝ) * x + 0 + 0 = _; ring)
  have hd2 := term_val_le_evalReal ex1_dual_d hdd (2 : Fin 3) ![x] (2 * x - 1)
    (by change (2 : ℝ) * x + 0 + -1 = _; ring)
  rcases le_total x (-1) with h1 | h1
  · have hdu : ex1_dual_d.evalReal hdd ![x] ≤ x := (evalReal_le_iff ex1_dual_d hdd ![x] x).mpr
      (forall_fin3 (P := fun j : Fin 3 ↦ dotProduct (ex1_dual_d.slope j) ![x] +
          ex1_dual_d.intercept j ≤ x)
        (by change (1 : ℝ) * x + 0 + 0 ≤ x; linarith)
        (by change (3 / 2 : ℝ) * x + 0 + 0 ≤ x; linarith)
        (by change (2 : ℝ) * x + 0 + -1 ≤ x; linarith))
    have hqu : ex1_q.evalReal hq ![x] ≤ -3 * x - 1 :=
      (evalReal_le_iff ex1_q hq ![x] (-3 * x - 1)).mpr
        (forall_fin4 (P := fun k : Fin 4 ↦ dotProduct (ex1_q.slope k) ![x] +
            ex1_q.intercept k ≤ -3 * x - 1)
          (by change (-3 : ℝ) * x + 0 + -1 ≤ _; linarith)
          (by change (-1 : ℝ) * x + 0 + 1 ≤ _; linarith)
          (by change (-1 / 2 : ℝ) * x + 0 + 1 ≤ _; linarith)
          (by change (1 : ℝ) * x + 0 + -2 ≤ _; linarith))
    have hpu : ex1_p.evalReal hp ![x] ≤ -2 * x - 1 :=
      (evalReal_le_iff ex1_p hp ![x] (-2 * x - 1)).mpr
        (forall_fin4 (P := fun i : Fin 4 ↦ dotProduct (ex1_p.slope i) ![x] +
            ex1_p.intercept i ≤ -2 * x - 1)
          (by change (-2 : ℝ) * x + 0 + -1 ≤ _; linarith)
          (by change (0 : ℝ) * x + 0 + 1 ≤ _; linarith)
          (by change (1 : ℝ) * x + 0 + 1 ≤ _; linarith)
          (by change (3 : ℝ) * x + 0 + -3 ≤ _; linarith))
    linarith
  rcases le_total x 0 with h0 | h0
  · have hdu : ex1_dual_d.evalReal hdd ![x] ≤ x := (evalReal_le_iff ex1_dual_d hdd ![x] x).mpr
      (forall_fin3 (P := fun j : Fin 3 ↦ dotProduct (ex1_dual_d.slope j) ![x] +
          ex1_dual_d.intercept j ≤ x)
        (by change (1 : ℝ) * x + 0 + 0 ≤ x; linarith)
        (by change (3 / 2 : ℝ) * x + 0 + 0 ≤ x; linarith)
        (by change (2 : ℝ) * x + 0 + -1 ≤ x; linarith))
    have hqu : ex1_q.evalReal hq ![x] ≤ 1 - x := (evalReal_le_iff ex1_q hq ![x] (1 - x)).mpr
      (forall_fin4 (P := fun k : Fin 4 ↦ dotProduct (ex1_q.slope k) ![x] +
          ex1_q.intercept k ≤ 1 - x)
        (by change (-3 : ℝ) * x + 0 + -1 ≤ _; linarith)
        (by change (-1 : ℝ) * x + 0 + 1 ≤ _; linarith)
        (by change (-1 / 2 : ℝ) * x + 0 + 1 ≤ _; linarith)
        (by change (1 : ℝ) * x + 0 + -2 ≤ _; linarith))
    have hpu : ex1_p.evalReal hp ![x] ≤ 1 := (evalReal_le_iff ex1_p hp ![x] 1).mpr
      (forall_fin4 (P := fun i : Fin 4 ↦ dotProduct (ex1_p.slope i) ![x] +
          ex1_p.intercept i ≤ 1)
        (by change (-2 : ℝ) * x + 0 + -1 ≤ _; linarith)
        (by change (0 : ℝ) * x + 0 + 1 ≤ _; linarith)
        (by change (1 : ℝ) * x + 0 + 1 ≤ _; linarith)
        (by change (3 : ℝ) * x + 0 + -3 ≤ _; linarith))
    linarith
  rcases le_total x 2 with h2 | h2
  · have hdu : ex1_dual_d.evalReal hdd ![x] ≤ 3 / 2 * x :=
      (evalReal_le_iff ex1_dual_d hdd ![x] (3 / 2 * x)).mpr
        (forall_fin3 (P := fun j : Fin 3 ↦ dotProduct (ex1_dual_d.slope j) ![x] +
            ex1_dual_d.intercept j ≤ 3 / 2 * x)
          (by change (1 : ℝ) * x + 0 + 0 ≤ _; linarith)
          (by change (3 / 2 : ℝ) * x + 0 + 0 ≤ _; linarith)
          (by change (2 : ℝ) * x + 0 + -1 ≤ _; linarith))
    have hqu : ex1_q.evalReal hq ![x] ≤ -1 / 2 * x + 1 :=
      (evalReal_le_iff ex1_q hq ![x] (-1 / 2 * x + 1)).mpr
        (forall_fin4 (P := fun k : Fin 4 ↦ dotProduct (ex1_q.slope k) ![x] +
            ex1_q.intercept k ≤ -1 / 2 * x + 1)
          (by change (-3 : ℝ) * x + 0 + -1 ≤ _; linarith)
          (by change (-1 : ℝ) * x + 0 + 1 ≤ _; linarith)
          (by change (-1 / 2 : ℝ) * x + 0 + 1 ≤ _; linarith)
          (by change (1 : ℝ) * x + 0 + -2 ≤ _; linarith))
    have hpu : ex1_p.evalReal hp ![x] ≤ x + 1 := (evalReal_le_iff ex1_p hp ![x] (x + 1)).mpr
      (forall_fin4 (P := fun i : Fin 4 ↦ dotProduct (ex1_p.slope i) ![x] +
          ex1_p.intercept i ≤ x + 1)
        (by change (-2 : ℝ) * x + 0 + -1 ≤ _; linarith)
        (by change (0 : ℝ) * x + 0 + 1 ≤ _; linarith)
        (by change (1 : ℝ) * x + 0 + 1 ≤ _; linarith)
        (by change (3 : ℝ) * x + 0 + -3 ≤ _; linarith))
    linarith
  · have hdu : ex1_dual_d.evalReal hdd ![x] ≤ 2 * x - 1 :=
      (evalReal_le_iff ex1_dual_d hdd ![x] (2 * x - 1)).mpr
        (forall_fin3 (P := fun j : Fin 3 ↦ dotProduct (ex1_dual_d.slope j) ![x] +
            ex1_dual_d.intercept j ≤ 2 * x - 1)
          (by change (1 : ℝ) * x + 0 + 0 ≤ _; linarith)
          (by change (3 / 2 : ℝ) * x + 0 + 0 ≤ _; linarith)
          (by change (2 : ℝ) * x + 0 + -1 ≤ _; linarith))
    have hqu : ex1_q.evalReal hq ![x] ≤ x - 2 := (evalReal_le_iff ex1_q hq ![x] (x - 2)).mpr
      (forall_fin4 (P := fun k : Fin 4 ↦ dotProduct (ex1_q.slope k) ![x] +
          ex1_q.intercept k ≤ x - 2)
        (by change (-3 : ℝ) * x + 0 + -1 ≤ _; linarith)
        (by change (-1 : ℝ) * x + 0 + 1 ≤ _; linarith)
        (by change (-1 / 2 : ℝ) * x + 0 + 1 ≤ _; linarith)
        (by change (1 : ℝ) * x + 0 + -2 ≤ _; linarith))
    have hpu : ex1_p.evalReal hp ![x] ≤ 3 * x - 3 :=
      (evalReal_le_iff ex1_p hp ![x] (3 * x - 3)).mpr
        (forall_fin4 (P := fun i : Fin 4 ↦ dotProduct (ex1_p.slope i) ![x] +
            ex1_p.intercept i ≤ 3 * x - 3)
          (by change (-2 : ℝ) * x + 0 + -1 ≤ _; linarith)
          (by change (0 : ℝ) * x + 0 + 1 ≤ _; linarith)
          (by change (1 : ℝ) * x + 0 + 1 ≤ _; linarith)
          (by change (3 : ℝ) * x + 0 + -3 ≤ _; linarith))
    linarith

/-- On `ex1_p` and `ex1_d` (with quotient `ex1_q` and remainder `ex1_r`), dividing `ex1_p` by
`ex1_q` produces quotient value `3 / 2 ≠ 1 = ex1_d(1)` at `x = 1` and identically `-∞` remainder.
-/
theorem counterexample_effectiveProp_b_ex1 :
    (quotientPoly ex1_p ex1_q).eval (fun _ ↦ 1) = ((3 / 2 : ℝ) : WithBot ℝ) ∧
      ex1_d.eval (fun _ ↦ 1) = ((1 : ℝ) : WithBot ℝ) ∧
      (quotientPoly ex1_p ex1_q).eval (fun _ ↦ 1) ≠ ex1_d.eval (fun _ ↦ 1) ∧
      (∀ x : Fin 1 → ℝ, (remainderPoly ex1_p ex1_q).eval x = ⊥) ∧
      (quotientPoly ex1_p (quotientPoly ex1_p ex1_d)).eval (fun _ ↦ 1) ≠
        ex1_d.eval (fun _ ↦ 1) ∧
      (∀ x : Fin 1 → ℝ, (remainderPoly ex1_p (quotientPoly ex1_p ex1_d)).eval x = ⊥) ∧
      ¬ IsDivisionPair ex1_p ex1_q ex1_d ex1_r ∧
      ¬ IsDivisionPair ex1_p (quotientPoly ex1_p ex1_d) ex1_d (remainderPoly ex1_p ex1_d) := by
  have hd : 0 < ex1_d.numTerms := Nat.zero_lt_succ _
  have hq : 0 < ex1_q.numTerms := Nat.zero_lt_succ _
  have hdd : 0 < ex1_dual_d.numTerms := Nat.zero_lt_succ _
  have hdual_pair : IsDivisionPair ex1_p ex1_q ex1_dual_d (TropPoly.bot 1) :=
    divisionPair_swap_of_exact hq fun v ↦ by rw [add_comm, ex1_dual_add_eq v]
  have hq_eq_canon : ∀ v, ex1_q.eval v = (quotientPoly ex1_p ex1_d).eval v :=
    ex1_isQuotient.eval_eq_quotientPoly hd
  have hq_canon_pos : 0 < (quotientPoly ex1_p ex1_d).numTerms := Nat.pos_of_ne_zero fun h0 ↦
    WithBot.coe_ne_bot ((ex1_q.coe_evalReal hq 0).trans
      ((hq_eq_canon 0).trans (TropPoly.eval_eq_bot_iff.mpr h0)))
  have hdual_pair_canon :
      IsDivisionPair ex1_p (quotientPoly ex1_p ex1_d) ex1_dual_d (TropPoly.bot 1) :=
    divisionPair_swap_of_exact hq_canon_pos fun v ↦ by
      rw [← hq_eq_canon v, add_comm, ex1_dual_add_eq v]
  have hval_dual : ex1_dual_d.eval (fun _ ↦ 1) = ((3 / 2 : ℝ) : WithBot ℝ) := by
    rw [eq_vec1 (fun _ : Fin 1 ↦ (1 : ℝ)), ← ex1_dual_d.coe_evalReal hdd ![1], WithBot.coe_inj]
    refine le_antisymm ((evalReal_le_iff ex1_dual_d hdd ![1] (3 / 2)).mpr
      (forall_fin3 (P := fun j : Fin 3 ↦ dotProduct (ex1_dual_d.slope j) ![1] +
          ex1_dual_d.intercept j ≤ 3 / 2)
        (by change (1 : ℝ) * 1 + 0 + 0 ≤ _; norm_num)
        (by change (3 / 2 : ℝ) * 1 + 0 + 0 ≤ _; norm_num)
        (by change (2 : ℝ) * 1 + 0 + -1 ≤ _; norm_num)))
      (term_val_le_evalReal ex1_dual_d hdd (1 : Fin 3) ![1] (3 / 2)
        (by change (3 / 2 : ℝ) * 1 + 0 + 0 = _; ring))
  have hval_d : ex1_d.eval (fun _ ↦ 1) = ((1 : ℝ) : WithBot ℝ) := by
    rw [eq_vec1 (fun _ : Fin 1 ↦ (1 : ℝ)), ← ex1_d.coe_evalReal hd ![1], WithBot.coe_inj]
    refine le_antisymm ((evalReal_le_iff ex1_d hd ![1] 1).mpr
      (forall_fin2 (P := fun j : Fin 2 ↦ dotProduct (ex1_d.slope j) ![1] +
          ex1_d.intercept j ≤ 1)
        (by change (1 : ℝ) * 1 + 0 + 0 ≤ _; norm_num)
        (by change (2 : ℝ) * 1 + 0 + -1 ≤ _; norm_num)))
      (term_val_le_evalReal ex1_d hd (0 : Fin 2) ![1] 1
        (by change (1 : ℝ) * 1 + 0 + 0 = _; ring))
  have hval_pq : (quotientPoly ex1_p ex1_q).eval (fun _ ↦ 1) = ((3 / 2 : ℝ) : WithBot ℝ) :=
    ((isDivisionPair_iff.mp hdual_pair).1.eval_eq_quotientPoly hq (fun _ ↦ 1)).symm.trans hval_dual
  have hval_pcanon :
      (quotientPoly ex1_p (quotientPoly ex1_p ex1_d)).eval (fun _ ↦ 1) =
        ((3 / 2 : ℝ) : WithBot ℝ) :=
    ((isDivisionPair_iff.mp hdual_pair_canon).1.eval_eq_quotientPoly hq_canon_pos
      (fun _ ↦ 1)).symm.trans hval_dual
  have hneq_pq : (quotientPoly ex1_p ex1_q).eval (fun _ ↦ 1) ≠ ex1_d.eval (fun _ ↦ 1) := by
    rw [hval_pq, hval_d]; exact mt WithBot.coe_inj.mp (by norm_num)
  have hneq_pcanon :
      (quotientPoly ex1_p (quotientPoly ex1_p ex1_d)).eval (fun _ ↦ 1) ≠
        ex1_d.eval (fun _ ↦ 1) := by
    rw [hval_pcanon, hval_d]; exact mt WithBot.coe_inj.mp (by norm_num)
  refine ⟨hval_pq, hval_d, hneq_pq,
    fun x ↦ (hdual_pair.eval_eq_remainderPoly hq x).symm.trans (TropPoly.eval_bot x),
    hneq_pcanon,
    fun x ↦ (hdual_pair_canon.eval_eq_remainderPoly hq_canon_pos x).symm.trans
      (TropPoly.eval_bot x),
    fun hpair ↦
      hneq_pq ((isDivisionPair_iff.mp hpair).1.eval_eq_quotientPoly hq (fun _ ↦ 1)).symm,
    fun hpair ↦
      hneq_pcanon ((isDivisionPair_iff.mp hpair).1.eval_eq_quotientPoly hq_canon_pos
        (fun _ ↦ 1)).symm⟩

/-! ### 4. Dimensionality Reduction: Counterexample, Affine/Linear Spans, and Orthonormal Basis -/

/-- Two-dimensional counterexample `p(x, y) = max(0, 2x)`, `d(x, y) = max(y, x + y)` with
nontrivial quotient `q(x, y) = max(-y, x - y)` whose divisor and quotient slope spans both fail
to be contained in the linear span of `p`'s slopes. -/
theorem counterexample_corollary_dimRed :
    ∃ p d : TropPoly 2, 0 < p.numTerms ∧ 0 < d.numTerms ∧ IsNontrivialDivision p d ∧
      ¬ (Submodule.span ℝ (Set.range d.slope) ≤ Submodule.span ℝ (Set.range p.slope)) ∧
      ¬ (Submodule.span ℝ (Set.range (quotientPoly p d).slope) ≤
          Submodule.span ℝ (Set.range p.slope)) := by
  let p : TropPoly 2 := ⟨2, ![![0, 0], ![2, 0]], ![0, 0]⟩
  let d : TropPoly 2 := ⟨2, ![![0, 1], ![1, 1]], ![0, 0]⟩
  let q : TropPoly 2 := ⟨2, ![![0, -1], ![1, -1]], ![0, 0]⟩
  have hp : 0 < p.numTerms := Nat.zero_lt_succ _
  have hd : 0 < d.numTerms := Nat.zero_lt_succ _
  have hq : 0 < q.numTerms := Nat.zero_lt_succ _
  have hqd_eq : ∀ v : Fin 2 → ℝ, q.eval v + d.eval v = p.eval v := fun v ↦ by
    let x := v 0; let y := v 1; rw [eq_vec2 v]
    rw [← q.coe_evalReal hq ![x, y], ← d.coe_evalReal hd ![x, y], ← p.coe_evalReal hp ![x, y],
      ← WithBot.coe_add, WithBot.coe_inj]
    have hp0 := term_val_le_evalReal p hp 0 ![x, y] 0 (by simp [p])
    have hp1 := term_val_le_evalReal p hp 1 ![x, y] (2 * x) (by simp [p])
    refine le_antisymm ?_ ?_
    · obtain ⟨k, hk⟩ := q.exists_term_eq_evalReal hq ![x, y]
      obtain ⟨j, hj⟩ := d.exists_term_eq_evalReal hd ![x, y]; rw [← hk, ← hj]
      rcases le_total x 0 with hx | hx <;>
        fin_cases k <;> fin_cases j <;> simp [q, d] <;> linarith
    · have hq0 := term_val_le_evalReal q hq 0 ![x, y] (-y) (by simp [q])
      have hq1 := term_val_le_evalReal q hq 1 ![x, y] (x - y) (by simp [q]; ring)
      have hd0 := term_val_le_evalReal d hd 0 ![x, y] y (by simp [d])
      have hd1 := term_val_le_evalReal d hd 1 ![x, y] (x + y) (by simp [d])
      obtain ⟨i, hi⟩ := p.exists_term_eq_evalReal hp ![x, y]; rw [← hi]
      fin_cases i <;> simp [p] <;> linarith
  have hq_isQuot : IsQuotient p d q :=
    (isDivisionPair_iff.mp (divisionPair_swap_of_exact hd fun v ↦ by rw [add_comm, hqd_eq v])).1
  have hnt : IsNontrivialDivision p d :=
    isNontrivialDivision_iff.mpr ⟨q, hq_isQuot, 0, (q.coe_evalReal hq 0) ▸ WithBot.bot_lt_coe _⟩
  let K : Submodule ℝ (Fin 2 → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) (1 : Fin 2))
  have hp_le_K : Submodule.span ℝ (Set.range p.slope) ≤ K := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [K, p]
  refine ⟨p, d, hp, hd, hnt, fun hd_le ↦ ?_, fun hq_le ↦ ?_⟩
  · have hmem : d.slope 0 ∈ K := hp_le_K (hd_le (Submodule.subset_span ⟨0, rfl⟩))
    have h1 : d.slope 0 1 = 0 := LinearMap.mem_ker.mp hmem
    simp [d] at h1
  · have hslope0 : ∀ k : Fin (quotientPoly p d).numTerms, (quotientPoly p d).slope k 1 = 0 :=
      fun k ↦ LinearMap.mem_ker.mp (hp_le_K (hq_le (Submodule.subset_span ⟨k, rfl⟩)))
    have hconst : (quotientPoly p d).eval ![0, -1] = (quotientPoly p d).eval ![0, 0] := by
      rw [TropPoly.eval_def, TropPoly.eval_def]
      exact congrArg (Finset.univ.sup ·) (funext fun k ↦ by
        simp [dotProduct, Fin.sum_univ_two, hslope0 k])
    rw [← hq_isQuot.eval_eq_quotientPoly hd ![0, -1],
      ← hq_isQuot.eval_eq_quotientPoly hd ![0, 0], ← q.coe_evalReal hq ![0, -1],
      ← q.coe_evalReal hq ![0, 0]] at hconst
    have hq_00 := le_antisymm
      ((evalReal_le_iff q hq ![0, 0] 0).mpr fun k ↦ by fin_cases k <;> simp [q])
      (term_val_le_evalReal q hq 0 ![0, 0] 0 (by simp [q]))
    have hq_0m1 := le_antisymm
      ((evalReal_le_iff q hq ![0, -1] 1).mpr fun k ↦ by fin_cases k <;> simp [q])
      (term_val_le_evalReal q hq 0 ![0, -1] 1 (by simp [q]))
    rw [hq_0m1, hq_00] at hconst
    exact one_ne_zero (WithBot.coe_inj.mp hconst)

/-- Every pairwise sum `q.slope k + d.slope j` of quotient and divisor slopes belongs to the
linear span of `p`'s slopes (and in fact to `affineSpan ℝ (Set.range p.slope)`). -/
theorem add_slope_mem_span_of_isQuotient {n : ℕ} {p d q : TropPoly n} (hq : IsQuotient p d q)
    (k : Fin q.numTerms) (j : Fin d.numTerms) :
    q.slope k + d.slope j ∈ Submodule.span ℝ (Set.range p.slope) := by
  have hmem : q.slope k + d.slope j ∈ p.newtonPolytope :=
    mem_newtonQuotientSet_iff.mp (slope_mem_newtonQuotientSet_of_isQuotient hq k) j
  rw [TropPoly.newtonPolytope_def] at hmem
  exact convexHull_min Submodule.subset_span (Submodule.convex _) hmem

private lemma pos_numTerms_of_isNontrivialDivision {n : ℕ} {p d q : TropPoly n}
    (hnt : IsNontrivialDivision p d) (hq : IsQuotient p d q) : 0 < q.numTerms := by
  rw [isNontrivialDivision_iff] at hnt; rcases hnt with ⟨q₀, hq₀, x, hlt⟩
  rw [hq₀.eval_eq hq x] at hlt
  exact Nat.pos_of_ne_zero fun h0 ↦ (ne_of_gt hlt) (TropPoly.eval_eq_bot_iff.mpr h0)

/-- Unconditional affine-direction inclusion: whenever tropical division of `p` by `d`
(`0 < d.numTerms`) is nontrivial with quotient `q`, both `vectorSpan ℝ (Set.range d.slope)` and
`vectorSpan ℝ (Set.range q.slope)` are contained in `vectorSpan ℝ (Set.range p.slope)`. -/
theorem vectorSpan_slope_le_of_isNontrivialDivision {n : ℕ} {p d q : TropPoly n}
    (hd : 0 < d.numTerms) (hnt : IsNontrivialDivision p d) (hq : IsQuotient p d q) :
    vectorSpan ℝ (Set.range d.slope) ≤ vectorSpan ℝ (Set.range p.slope) ∧
      vectorSpan ℝ (Set.range q.slope) ≤ vectorSpan ℝ (Set.range p.slope) := by
  have hq_pos : 0 < q.numTerms := pos_numTerms_of_isNontrivialDivision hnt hq
  have haff : ∀ (k : Fin q.numTerms) (j : Fin d.numTerms),
      q.slope k + d.slope j ∈ affineSpan ℝ (Set.range p.slope) := fun k j ↦ by
    have hmem := mem_newtonQuotientSet_iff.mp (slope_mem_newtonQuotientSet_of_isQuotient hq k) j
    rw [TropPoly.newtonPolytope_def] at hmem
    exact convexHull_subset_affineSpan (Set.range p.slope) hmem
  constructor
  · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨_, ⟨j₁, rfl⟩, _, ⟨j₂, rfl⟩, rfl⟩
    have hsub := vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
      (haff ⟨0, hq_pos⟩ j₁) (haff ⟨0, hq_pos⟩ j₂)
    have heq : (q.slope ⟨0, hq_pos⟩ + d.slope j₁) -ᵥ (q.slope ⟨0, hq_pos⟩ + d.slope j₂) =
        d.slope j₁ -ᵥ d.slope j₂ := by ext m; simp [vsub_eq_sub]
    rwa [heq] at hsub
  · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨_, ⟨k₁, rfl⟩, _, ⟨k₂, rfl⟩, rfl⟩
    have hsub := vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
      (haff k₁ ⟨0, hd⟩) (haff k₂ ⟨0, hd⟩)
    have heq : (q.slope k₁ + d.slope ⟨0, hd⟩) -ᵥ (q.slope k₂ + d.slope ⟨0, hd⟩) =
        q.slope k₁ -ᵥ q.slope k₂ := by ext m; simp [vsub_eq_sub]
    rwa [heq] at hsub

/-- Necessary and sufficient condition for linear-span dimensionality reduction: under
`0 < d.numTerms` and nontrivial division of `p` by `d` with quotient `q`, the linear spans of
`d.slope` and `q.slope` both lie in `Submodule.span ℝ (Set.range p.slope)` if and only if at
least one divisor slope `d.slope j` lies in `Submodule.span ℝ (Set.range p.slope)`. -/
theorem span_slope_le_iff_exists_mem_span {n : ℕ} {p d q : TropPoly n}
    (hd : 0 < d.numTerms) (hnt : IsNontrivialDivision p d) (hq : IsQuotient p d q) :
    (Submodule.span ℝ (Set.range d.slope) ≤ Submodule.span ℝ (Set.range p.slope) ∧
      Submodule.span ℝ (Set.range q.slope) ≤ Submodule.span ℝ (Set.range p.slope)) ↔
      ∃ j : Fin d.numTerms, d.slope j ∈ Submodule.span ℝ (Set.range p.slope) := by
  let S := Submodule.span ℝ (Set.range p.slope)
  have hq_pos : 0 < q.numTerms := pos_numTerms_of_isNontrivialDivision hnt hq
  refine ⟨fun ⟨hd_le, _⟩ ↦ ⟨⟨0, hd⟩, hd_le (Submodule.subset_span ⟨⟨0, hd⟩, rfl⟩)⟩,
    fun ⟨j₀, hj₀⟩ ↦ ?_⟩
  have hq_mem : ∀ k : Fin q.numTerms, q.slope k ∈ S := fun k ↦ by
    simpa [add_sub_cancel_right] using S.sub_mem (add_slope_mem_span_of_isQuotient hq k j₀) hj₀
  have hd_mem : ∀ j : Fin d.numTerms, d.slope j ∈ S := fun j ↦ by
    simpa [add_sub_cancel_left] using
      S.sub_mem (add_slope_mem_span_of_isQuotient hq ⟨0, hq_pos⟩ j) (hq_mem ⟨0, hq_pos⟩)
  exact ⟨Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hd_mem j),
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hq_mem k)⟩

/-- Whenever `0 ∈ Set.range d.slope` (in particular for `d = TropPoly.zeroConst n`) and division
of `p` by `d` is nontrivial with quotient `q`, both divisor and quotient slope spans lie in
`Submodule.span ℝ (Set.range p.slope)`. -/
theorem span_slope_le_of_zero_mem_range {n : ℕ} {p d q : TropPoly n}
    (h0 : 0 ∈ Set.range d.slope) (hnt : IsNontrivialDivision p d) (hq : IsQuotient p d q) :
    Submodule.span ℝ (Set.range d.slope) ≤ Submodule.span ℝ (Set.range p.slope) ∧
      Submodule.span ℝ (Set.range q.slope) ≤ Submodule.span ℝ (Set.range p.slope) := by
  rcases h0 with ⟨j₀, hj₀⟩
  have hd : 0 < d.numTerms := Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨j₀⟩).ne'
  exact (span_slope_le_iff_exists_mem_span hd hnt hq).mpr
    ⟨j₀, hj₀.symm ▸ (Submodule.span ℝ (Set.range p.slope)).zero_mem⟩

namespace TropPoly

/-- Pullback of a reduced `r`-variate tropical polynomial `p_red` along `Qᵀ : ℝ^n → ℝ^r`,
mapping each slope vector `a_i ∈ ℝ^r` to `Q *ᵥ a_i ∈ ℝ^n`. -/
@[expose] def pullback {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ) (p_red : TropPoly r) :
    TropPoly n :=
  ⟨p_red.numTerms, fun i ↦ Q *ᵥ p_red.slope i, p_red.intercept⟩

theorem pullback_def {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ) (p_red : TropPoly r) :
    p_red.pullback Q = ⟨p_red.numTerms, fun i ↦ Q *ᵥ p_red.slope i, p_red.intercept⟩ := (rfl)

@[simp] theorem pullback_numTerms {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ)
    (p_red : TropPoly r) : (p_red.pullback Q).numTerms = p_red.numTerms := (rfl)

@[simp] theorem pullback_slope {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ) (p_red : TropPoly r)
    (i : Fin (p_red.pullback Q).numTerms) :
    (p_red.pullback Q).slope i = Q *ᵥ p_red.slope i := (rfl)

@[simp] theorem pullback_intercept {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ) (p_red : TropPoly r)
    (i : Fin (p_red.pullback Q).numTerms) :
    (p_red.pullback Q).intercept i = p_red.intercept i := (rfl)

private lemma dotProduct_mulVec_eq_transpose {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ)
    (a : Fin r → ℝ) (x : Fin n → ℝ) : dotProduct (Q *ᵥ a) x = dotProduct a (Qᵀ *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Evaluating `p_red.pullback Q` at `x ∈ ℝ^n` equals evaluating `p_red` at `Qᵀ *ᵥ x ∈ ℝ^r`. -/
@[simp] theorem eval_pullback {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℝ) (p_red : TropPoly r)
    (x : Fin n → ℝ) : (p_red.pullback Q).eval x = p_red.eval (Qᵀ *ᵥ x) := by
  rw [eval_def, eval_def, pullback_def]
  exact congrArg (Finset.univ.sup ·) (funext fun i ↦
    congrArg WithBot.some (congrArg (· + p_red.intercept i)
      (dotProduct_mulVec_eq_transpose Q (p_red.slope i) x)))

end TropPoly

private lemma eval_eq_pullback_transpose_of_le_pullback {n r : ℕ} {Q : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) {g : TropPoly n} {f_red : TropPoly r}
    (hle : ∀ x : Fin n → ℝ, g.eval x ≤ (f_red.pullback Q).eval x) (x : Fin n → ℝ) :
    g.eval x = (g.pullback Qᵀ).eval (Qᵀ *ᵥ x) := by
  have hslope : ∀ k : Fin g.numTerms, g.slope k = Q *ᵥ (Qᵀ *ᵥ g.slope k) := fun k ↦ by
    have henf := (TropPoly.eval_le_iff_enf_le g (f_red.pullback Q)).mp hle (g.slope k)
    have hg_ne : g.enf (g.slope k) ≠ ⊥ :=
      mt TropPoly.enf_eq_bot_iff.mp (not_not.mpr (g.slope_mem_newtonPolytope k))
    have hmem : g.slope k ∈ (f_red.pullback Q).newtonPolytope := Classical.byContradiction
      fun hnot ↦ hg_ne (le_bot_iff.mp ((TropPoly.enf_eq_bot_iff.mpr hnot) ▸ henf))
    rw [TropPoly.newtonPolytope_def] at hmem
    have hcol : g.slope k ∈ LinearMap.range Q.mulVecLin :=
      convexHull_min (by rintro _ ⟨i, rfl⟩; exact ⟨f_red.slope i, rfl⟩)
        (LinearMap.range Q.mulVecLin).convex hmem
    obtain ⟨u, hu⟩ := hcol
    change Q *ᵥ u = g.slope k at hu
    rw [← hu]
    exact (congrArg (Q *ᵥ ·) (by rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec])).symm
  rw [TropPoly.eval_def, TropPoly.eval_def, TropPoly.pullback_def]
  refine congrArg (Finset.univ.sup ·) (funext fun k ↦ ?_)
  have hdot : dotProduct (g.slope k) x = dotProduct (Qᵀ *ᵥ g.slope k) (Qᵀ *ᵥ x) := by
    conv_lhs => rw [hslope k]
    exact TropPoly.dotProduct_mulVec_eq_transpose Q (Qᵀ *ᵥ g.slope k) x
  exact congrArg WithBot.some (congrArg (· + g.intercept k) hdot)

/-- Orthonormal subspace dimensionality reduction: if `Q : Matrix (Fin n) (Fin r) ℝ` has
orthonormal columns (`Qᵀ * Q = 1`) and `0 < d_red.numTerms`, pulling back `(quotientPoly p_red
d_red, remainderPoly p_red d_red)` along `Qᵀ` yields a quotient–remainder pair for `p_red.pullback
Q` divided by `d_red.pullback Q`. -/
theorem isDivisionPair_pullback_of_orthonormal {n r : ℕ} {Q : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) (p_red d_red : TropPoly r) (hd : 0 < d_red.numTerms) :
    IsDivisionPair (p_red.pullback Q) (d_red.pullback Q)
      ((quotientPoly p_red d_red).pullback Q) ((remainderPoly p_red d_red).pullback Q) := by
  have hQ_right : ∀ y : Fin r → ℝ, Qᵀ *ᵥ (Q *ᵥ y) = y := fun y ↦ by
    rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hQT_eval : ∀ (g : TropPoly n) (y : Fin r → ℝ),
      (g.pullback Qᵀ).eval y = g.eval (Q *ᵥ y) := fun g y ↦ by
    rw [TropPoly.eval_pullback, Matrix.transpose_transpose]
  rw [isDivisionPair_iff, isQuotient_iff, isRemainder_iff]
  refine ⟨⟨fun x ↦ ?_, fun q' hq' x ↦ ?_⟩, ⟨fun x ↦ ?_, fun r' hr' x ↦ ?_⟩⟩
  · simp only [TropPoly.eval_pullback]
    exact eval_quotientPoly_add_le p_red d_red hd (Qᵀ *ᵥ x)
  · let j₀ : Fin d_red.numTerms := ⟨0, hd⟩
    let f_red := p_red.add (TropPoly.monomial (-d_red.slope j₀) (-d_red.intercept j₀))
    have hq'_le_f : ∀ z : Fin n → ℝ, q'.eval z ≤ (f_red.pullback Q).eval z := fun z ↦ by
      have hz := hq' z
      rw [TropPoly.eval_pullback, TropPoly.eval_pullback] at hz
      have h1 := (add_le_add_right (d_red.term_le_eval j₀ (Qᵀ *ᵥ z)) (q'.eval z)).trans hz
      rw [TropPoly.eval_pullback, TropPoly.eval_add, TropPoly.eval_monomial]
      have h2 := add_le_add_left h1
        ((-dotProduct (d_red.slope j₀) (Qᵀ *ᵥ z) - d_red.intercept j₀ : ℝ) : WithBot ℝ)
      have hcancel : q'.eval z +
          ((dotProduct (d_red.slope j₀) (Qᵀ *ᵥ z) + d_red.intercept j₀ : ℝ) : WithBot ℝ) +
          ((-dotProduct (d_red.slope j₀) (Qᵀ *ᵥ z) - d_red.intercept j₀ : ℝ) : WithBot ℝ) =
          q'.eval z := by
        rw [add_assoc, ← WithBot.coe_add]
        have hz0 : (dotProduct (d_red.slope j₀) (Qᵀ *ᵥ z) + d_red.intercept j₀) +
            (-dotProduct (d_red.slope j₀) (Qᵀ *ᵥ z) - d_red.intercept j₀) = 0 := by ring
        rw [hz0, add_coe_zero_withBot]
      rw [hcancel] at h2
      have hneg : dotProduct (-d_red.slope j₀) (Qᵀ *ᵥ z) + -d_red.intercept j₀ =
          -dotProduct (d_red.slope j₀) (Qᵀ *ᵥ z) - d_red.intercept j₀ := by
        rw [neg_dotProduct]; ring
      rwa [hneg]
    rw [eval_eq_pullback_transpose_of_le_pullback hQ hq'_le_f x,
      TropPoly.eval_pullback Q (quotientPoly p_red d_red) x]
    refine le_eval_quotientPoly_of_add_le hd (fun y ↦ ?_) (Qᵀ *ᵥ x)
    have hy := hq' (Q *ᵥ y)
    rwa [← hQT_eval q' y, TropPoly.eval_pullback Q d_red, TropPoly.eval_pullback Q p_red,
      hQ_right y] at hy
  · simp only [TropPoly.eval_pullback]
    exact eval_quotientPoly_add_sup_eval_remainderPoly p_red d_red hd (Qᵀ *ᵥ x)
  · have hr'_le_p : ∀ z : Fin n → ℝ, r'.eval z ≤ (p_red.pullback Q).eval z :=
      fun z ↦ le_sup_right.trans_eq (hr' z)
    rw [eval_eq_pullback_transpose_of_le_pullback hQ hr'_le_p x,
      TropPoly.eval_pullback Q (remainderPoly p_red d_red) x]
    refine eval_remainderPoly_le_of_sup_eq hd (fun y ↦ ?_) (Qᵀ *ᵥ x)
    have hy := hr' (Q *ᵥ y)
    rwa [← hQT_eval r' y, TropPoly.eval_pullback Q (quotientPoly p_red d_red),
      TropPoly.eval_pullback Q d_red, TropPoly.eval_pullback Q p_red, hQ_right y] at hy

/-- Under orthonormal columns `Qᵀ * Q = 1` and `0 < d_red.numTerms`, the canonical quotient of
`p_red.pullback Q` by `d_red.pullback Q` evaluates to `(quotientPoly p_red d_red).eval (Qᵀ *ᵥ x)`.
-/
theorem quotientPoly_pullback_eval_eq {n r : ℕ} {Q : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) (p_red d_red : TropPoly r) (hd : 0 < d_red.numTerms) (x : Fin n → ℝ) :
    (quotientPoly (p_red.pullback Q) (d_red.pullback Q)).eval x =
      (quotientPoly p_red d_red).eval (Qᵀ *ᵥ x) := by
  have hd' : 0 < (d_red.pullback Q).numTerms := hd
  exact ((isDivisionPair_iff.mp
    (isDivisionPair_pullback_of_orthonormal hQ p_red d_red hd)).1.eval_eq_quotientPoly hd'
      x).symm.trans (TropPoly.eval_pullback Q (quotientPoly p_red d_red) x)

/-- Under orthonormal columns `Qᵀ * Q = 1` and `0 < d_red.numTerms`, the canonical remainder of
`p_red.pullback Q` by `d_red.pullback Q` evaluates to
`(remainderPoly p_red d_red).eval (Qᵀ *ᵥ x)`. -/
theorem remainderPoly_pullback_eval_eq {n r : ℕ} {Q : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) (p_red d_red : TropPoly r) (hd : 0 < d_red.numTerms) (x : Fin n → ℝ) :
    (remainderPoly (p_red.pullback Q) (d_red.pullback Q)).eval x =
      (remainderPoly p_red d_red).eval (Qᵀ *ᵥ x) := by
  have hd' : 0 < (d_red.pullback Q).numTerms := hd
  exact ((isDivisionPair_pullback_of_orthonormal hQ p_red d_red hd).eval_eq_remainderPoly hd'
    x).symm.trans (TropPoly.eval_pullback Q (remainderPoly p_red d_red) x)

/-- Direct subspace dimensionality reduction: if `Q` has orthonormal columns (`Qᵀ * Q = 1`) and
every slope of `p` and `d` lies in the column space `Set.range Q.mulVec`, then dividing `p` by
`d` in `ℝ^n` agrees pointwise with dividing `p.pullback Qᵀ` by `d.pullback Qᵀ` in `ℝ^r` and
evaluating at `Qᵀ *ᵥ x`. -/
theorem quotientPoly_eq_pullback_of_orthonormal_range {n r : ℕ} {Q : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) {p d : TropPoly n} (hd : 0 < d.numTerms)
    (hp_col : Set.range p.slope ⊆ Set.range Q.mulVec)
    (hd_col : Set.range d.slope ⊆ Set.range Q.mulVec) (x : Fin n → ℝ) :
    (quotientPoly p d).eval x =
        (quotientPoly (p.pullback Qᵀ) (d.pullback Qᵀ)).eval (Qᵀ *ᵥ x) ∧
      (remainderPoly p d).eval x =
        (remainderPoly (p.pullback Qᵀ) (d.pullback Qᵀ)).eval (Qᵀ *ᵥ x) := by
  have hp_eq : (p.pullback Qᵀ).pullback Q = p := by
    rcases p with ⟨mp, sp, ip⟩; dsimp only [TropPoly.pullback]; congr 1; funext i
    obtain ⟨u, hu⟩ := hp_col ⟨i, rfl⟩; dsimp only at hu
    rw [← hu]; exact congrArg (Q *ᵥ ·) (by rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec])
  have hd_eq : (d.pullback Qᵀ).pullback Q = d := by
    rcases d with ⟨md, sd, id⟩; dsimp only [TropPoly.pullback]; congr 1; funext j
    obtain ⟨u, hu⟩ := hd_col ⟨j, rfl⟩; dsimp only at hu
    rw [← hu]; exact congrArg (Q *ᵥ ·) (by rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec])
  have hd_red : 0 < (d.pullback Qᵀ).numTerms := hd
  rw [← quotientPoly_pullback_eval_eq hQ (p.pullback Qᵀ) (d.pullback Qᵀ) hd_red x,
    ← remainderPoly_pullback_eval_eq hQ (p.pullback Qᵀ) (d.pullback Qᵀ) hd_red x, hp_eq, hd_eq]
  exact ⟨rfl, rfl⟩

end Papers.arxiv_2306_15157
