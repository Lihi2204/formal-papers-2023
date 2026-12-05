module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: DARÍO GARCÍA, MELISSA ROBLES,
   "PSEUDOFINITENESS AND MEASURABILITY OF THE EVERYWHERE INFINITE FOREST", arXiv:2309.00991,
   https://arxiv.org/abs/2309.00991, DOI: https://doi.org/10.1017/jsl.2025.10172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00991.Defs
public import Papers.arxiv_2309_00991.StabilityRanks
public import Papers.arxiv_2309_00991.SteinerInvariants
public import Papers.arxiv_2309_00991.MorleyRank
public import Papers.arxiv_2309_00991.ForestUltraproducts
public import Papers.arxiv_2309_00991.PseudofiniteCountingNVar

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_00991.AcyclicGraphs
import Papers.arxiv_2309_00991.DistLangBridge
import Papers.arxiv_2309_00991.QuantifierElimination
import Papers.arxiv_2309_00991.TreeStability
import Papers.arxiv_2309_00991.DefinableCounting

/-!
# One-Variable Pseudofinite Dimension and Morley Rank in $\mathcal{T}_\infty$
(`arXiv:2309.00991v1`, §6)

Exact equality between the ordinal Morley rank (and generic SU-rank) and the Hessenberg
evaluation $(\omega \cdot m) \oplus n$ of the lexicographic leading pair-degree $(m, n)$ for every
nonempty $1$-variable definable set in a forest ultraproduct (`IsForestUltraproduct H d U`),
formalizing the base case $k = 1$ of Theorem 6.2 in Darío García & Melissa Robles,
*"Pseudofiniteness and measurability of the everywhere infinite forest"*, *J. Symbolic Logic*
(2025), DOI `10.1017/jsl.2025.10172` (`arXiv:2309.00991v1`), verified under standard Lean axioms.

## Main declarations

* `hasOrdMorleyRankIn_oneVar_of_isForestUltraproduct_dist`,
  `hasOrdMorleyRankIn_oneVar_of_isForestUltraproduct_graph`: exact case $k = 1$ of Theorem 6.2
  in `distLang` and `Language.graph`.
* `exists_generic_oneVar_of_isForestUltraproduct_dist`,
  `exists_generic_oneVar_of_isForestUltraproduct_graph`: generic realization attaining
  `SU = RM = (ω * m) ⊕ n`.

## Source correspondence

* `main.tex` (`arXiv:2309.00991v1`): §6 Theorem 6.2 case $k = 1$
  (`L1256–1267`).

## Formalization notes

* `main.tex` `L1264` evaluates the sphere cardinality via $(\beta - \deg(c))(\beta - 1)^{\ell - 1}$
  without isolating $\ell = 0$, where the sphere is a singleton of cardinality `1` and Morley rank
  `0`; our formalization treats $\ell = 0$ and $\ell \ge 1$ uniformly via quantifier elimination
  over finite convex-closure spheres and the far-distance complement.
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set Filter Ordinal Cardinal
open scoped Cardinal Ordinal

universe uL vL wL

/-! ## Section 1: Saturation Helpers, `outerDistFormula`, and Avoided-Branch Spheres -/

private lemma exists_cast_rep_tuple_one {V : ℕ → Type*} (U : Ultrafilter ℕ) {m : ℕ}
    (a : Fin m → (U : Filter ℕ).Product V) :
    ∃ a_rep : Fin m → ∀ k, V k, a = fun r ↦ (a_rep r : (U : Filter ℕ).Product V) :=
  ⟨fun r ↦ @Quotient.out _ ((U : Filter ℕ).productSetoid V) (a r),
    funext fun r ↦ (@Quotient.out_eq _ ((U : Filter ℕ).productSetoid V) (a r)).symm⟩

private lemma isTypeSaturated_dist_of_isForestUltraproduct {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) :
    let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
      distStructure (ultraproductGraph H U)
    distLang.IsTypeSaturated ((U : Filter ℕ).Product V) ℵ₁ := by
  let _ : ∀ k, Nonempty (V k) := (isForestUltraproduct_iff.mp hF).1
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  have hsat := isTypeSaturated_ultraproduct_distLang_aleph1_of_cofinite V U
    (isForestUltraproduct_iff.mp hF).2.2.1
  exact hF.model_T_infty_dist.1 ▸ hsat

private lemma degreeOf_zero_eq_zero_of_bound {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {q P_bound : MvPolynomial (Fin 2) ℤ}
    (hP : ∀ s ∈ P_bound.support, s 0 = 0)
    (hnonneg : ∀ᶠ k in (U : Filter ℕ),
      0 ≤ MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] q)
    (hub : ∀ᶠ k in (U : Filter ℕ),
      MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] q ≤
        MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] P_bound) :
    ∀ s ∈ q.support, s 0 = 0 := by
  classical
  intro s₀ hs₀
  by_contra hs₀_pos
  have hq_ne : q ≠ 0 := MvPolynomial.support_nonempty.mp ⟨s₀, hs₀⟩
  have hq_lc : 0 < leadingCoeffLex q := leadingCoeffLex_pos_of_eventually_nonneg hF hq_ne hnonneg
  have hdeg_pos : 0 < (leadingPairDeg q).1 := by
    have hle := monomialPairDeg_le_leadingPairDeg hs₀
    rw [monomialPairDeg_apply, Prod.Lex.le_iff] at hle
    simp only [ofLex_toLex] at hle
    omega
  let R : MvPolynomial (Fin 2) ℤ := P_bound - q
  have hR_nonneg : ∀ᶠ k in (U : Filter ℕ),
      0 ≤ MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] R :=
    hub.mono fun k hk ↦ by simp only [R, map_sub]; linarith
  have hR_coeff : R.coeff (leadingExpLex q) = -leadingCoeffLex q := by
    have hP_coeff : P_bound.coeff (leadingExpLex q) = 0 := by
      by_contra hne
      have h0 := hP _ (MvPolynomial.mem_support_iff.mpr hne)
      rw [leadingExpLex_zero] at h0; omega
    simp [R, hP_coeff, leadingCoeffLex_def]
  have hR_ne : R ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : MvPolynomial (Fin 2) ℤ ↦ p.coeff (leadingExpLex q)) h0
    simp [hR_coeff] at this
    omega
  have hR_ub : ∀ w ∈ R.support,
      toLex (w 0, w 1) ≤ toLex (leadingPairDeg q) := fun w hw ↦ by
    have hmem : w ∈ P_bound.support ∨ w ∈ q.support := by
      rw [MvPolynomial.mem_support_iff] at hw
      by_contra hnot
      rw [not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff] at hnot
      push Not at hnot; simp [R, hnot.1, hnot.2] at hw
    rcases hmem with hwP | hwq
    · have hw0 := hP w hwP
      rw [Prod.Lex.le_iff]; simp only [ofLex_toLex]; omega
    · simpa [monomialPairDeg_apply] using monomialPairDeg_le_leadingPairDeg hwq
  have hR_deg : leadingPairDeg R = leadingPairDeg q := by
    have hexp_mem : Finsupp.equivFunOnFinite.symm ![(leadingPairDeg q).1, (leadingPairDeg q).2] ∈
        R.support := by
      have he : Finsupp.equivFunOnFinite.symm ![(leadingPairDeg q).1, (leadingPairDeg q).2] =
          leadingExpLex q := by
        ext i; fin_cases i <;> simp
      rw [he, MvPolynomial.mem_support_iff, hR_coeff]; omega
    exact (leadingPairDeg_eq_iff hR_ne).mpr ⟨hexp_mem, hR_ub⟩
  have hR_exp : leadingExpLex R = leadingExpLex q := by
    ext i; fin_cases i <;> simp [hR_deg]
  have hR_neg_lc : leadingCoeffLex R < 0 := by
    rw [leadingCoeffLex_def, hR_exp, hR_coeff]; omega
  have hR_pos_lc := leadingCoeffLex_pos_of_eventually_nonneg hF hR_ne hR_nonneg
  omega

private noncomputable def outerDistFormula (m K : ℕ) : distLang.Formula (Fin 1 ⊕ Fin m) :=
  Formula.iInf fun i : Fin m ↦ Formula.iInf fun k : Fin (K + 1) ↦
    ∼(distAtomFormula k.1 (.var (.inl 0)) (.var (.inr i)))

private lemma realize_outerDistFormula_iff {W : Type*} (G : SimpleGraph W) (m K : ℕ)
    (x : Fin 1 → W) (a : Fin m → W) :
    @Formula.Realize distLang W (distStructure G) (Fin 1 ⊕ Fin m) (outerDistFormula m K)
        (Sum.elim x a) ↔
      ∀ i : Fin m, (K : ℕ∞) < G.edist (x 0) (a i) := by
  let _ : distLang.Structure W := distStructure G
  simp only [outerDistFormula, Formula.realize_iInf, Formula.realize_not,
    realize_distAtomFormula, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h i ↦ lt_of_not_ge fun hle ↦ ?_, fun h i k heq ↦ ?_⟩
  · have hne_top : G.edist (x 0) (a i) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top K) hle
    let d := (G.edist (x 0) (a i)).toNat
    have hd : d ≤ K := ENat.toNat_le_of_le_natCast hle
    exact h i ⟨d, Nat.lt_succ_of_le hd⟩ (ENat.natCast_toNat hne_top).symm
  · have hlt := h i; rw [heq] at hlt
    exact absurd (Nat.cast_lt.mp hlt) (Nat.not_lt.mpr (Nat.lt_succ_iff.mp k.2))

private lemma hasOrdMorleyRankIn_outerDistFormula {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {m : ℕ} (K : ℕ)
    (a : Fin m → (U : Filter ℕ).Product V) :
    let M := (U : Filter ℕ).Product V
    let G := ultraproductGraph H U
    let _ : distLang.Structure M := distStructure G
    ((outerDistFormula m K).instParam a).HasOrdMorleyRankIn M (ω : Ordinal.{0}) := by
  classical
  let M := (U : Filter ℕ).Product V; let G := ultraproductGraph H U
  let _ : distLang.Structure M := distStructure G
  let _ : Nonempty M := (hF.infinite).nonempty
  have hM_dist : M ⊨ T_infty_dist := hF.model_T_infty_dist.2
  have htop := hasOrdMorleyRankIn_top_T_infty_dist G rfl hM_dist
  rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
    ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff] at htop ⊢
  let negOuter : distLang[[M]].Formula (Fin 1) := ∼((outerDistFormula m K).instParam a)
  have hnot_neg : ¬ negOuter.OrdMorleyRankGeIn M (ω : Ordinal.{0}) := by
    let ψ : (Fin m × Fin (K + 1)) → distLang[[M]].Formula (Fin 1) := fun p ↦
      (distAtomFormula p.2.1 (.var (.inl (0 : Fin 1))) (.var (.inr 0))).instParam ![a p.1]
    have himp : ∀ x : Fin 1 → M,
        negOuter.Realize x → (Formula.iSup ψ).Realize x := fun x hx ↦ by
      dsimp only [negOuter] at hx
      rw [Formula.realize_not, Formula.realize_instParam,
        realize_outerDistFormula_iff G m K x a] at hx
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      have hne_top : G.edist (x 0) (a i) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top K) hi
      let r : Fin (K + 1) :=
        ⟨(G.edist (x 0) (a i)).toNat, Nat.lt_succ_of_le (ENat.toNat_le_of_le_natCast hi)⟩
      refine Formula.realize_iSup.mpr ⟨(i, r), ?_⟩
      simp only [ψ, Formula.realize_instParam, realize_distAtomFormula, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
      exact (ENat.natCast_toNat hne_top).symm
    intro hge
    have hsup := Formula.OrdMorleyRankGeIn.of_imp himp hge
    rw [Formula.ordMorleyRankGeIn_iSup_iff] at hsup
    obtain ⟨p, hp⟩ := hsup
    have hat := hasOrdMorleyRankIn_distAtom_T_infty_dist G rfl hM_dist (a p.1) p.2.1
    rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
      ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff] at hat
    have hlt : ((p.2.1 + 1 : ℕ) : Ordinal.{0}) ≤ ω := (Ordinal.natCast_lt_omega0 _).le
    rw [Nat.cast_add_one] at hlt
    exact hat.2 (hp.anti_left hlt)
  refine ⟨?_, fun hsucc ↦ htop.2 (hsucc.of_imp fun _ _ ↦ by simp)⟩
  have hdisj : (((outerDistFormula m K).instParam a ⊔ negOuter : distLang[[M]].Formula (Fin 1))
      ).OrdMorleyRankGeIn M (ω : Ordinal.{0}) :=
    (Formula.OrdMorleyRankGeIn.congr (fun x ↦ by simp [negOuter, Classical.em])).mp htop.1
  rw [Formula.ordMorleyRankGeIn_sup_iff] at hdisj
  exact hdisj.resolve_right hnot_neg

private lemma outerDistFormula_counting {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {m : ℕ} (K : ℕ)
    (a : Fin m → (U : Filter ℕ).Product V) :
    ∃ p : MvPolynomial (Fin 2) ℤ,
      nonstdCardDist H U (outerDistFormula m K) a =
        evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p ∧
      leadingPairDeg p = (1, 0) ∧ leadingCoeffLex p = 1 := by
  classical
  let negOuterF : distLang.Formula (Fin 1 ⊕ Fin m) := ∼(outerDistFormula m K)
  obtain ⟨q, hq⟩ := nonstdCardDist_eq_evalNonstdPoly_of_oneVar hF negOuterF a
  obtain ⟨a_rep, rfl⟩ := exists_cast_rep_tuple_one U a
  let _ : ∀ k, Nonempty (V k) := (isForestUltraproduct_iff.mp hF).1
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  let c : ℕ := m * 2 ^ K
  let P_bound : MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.monomial (Finsupp.single (1 : Fin 2) K) (c : ℤ)
  have hP_zero : ∀ s ∈ P_bound.support, s 0 = 0 := fun s hs ↦ by
    have hsub := MvPolynomial.support_monomial_subset hs
    rw [Finset.mem_singleton] at hsub
    simp [hsub]
  have hev_nonneg : ∀ᶠ k in (U : Filter ℕ),
      0 ≤ MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] q := by
    have hq' := hq
    rw [nonstdCardDist_cast, evalNonstdPoly_eq_germ, toFilterGerm_eq_iff] at hq'
    exact hq'.mono fun k hk ↦ by dsimp only at hk; rw [← hk]; exact Int.natCast_nonneg _
  have hev_ub : ∀ᶠ k in (U : Filter ℕ),
      MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] q ≤
        MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] P_bound := by
    have hq' := hq
    rw [nonstdCardDist_cast, evalNonstdPoly_eq_germ, toFilterGerm_eq_iff] at hq'
    have hreg := (isForestUltraproduct_iff.mp hF).2.1
    have hd1 := (isForestUltraproduct_iff.mp hF).2.2.2.1 1
    refine (hq'.and hd1).mono fun k ⟨hk_q, hk_d⟩ ↦ ?_
    dsimp only at hk_q
    rw [← hk_q]
    let B_k : Finset (V k) :=
      Finset.univ.biUnion fun i : Fin m ↦ ((H k).metricBall (a_rep i k) K).toFinset
    have hsub : {x : Fin 1 → V k | negOuterF.Realize (Sum.elim x (fun r ↦ a_rep r k))} ⊆
        (fun y : V k ↦ (fun _ : Fin 1 ↦ y)) '' (B_k : Set (V k)) := by
      rintro x hx
      rw [Set.mem_ofPred_eq] at hx
      dsimp only [negOuterF] at hx
      rw [Formula.realize_not, realize_outerDistFormula_iff] at hx
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      refine ⟨x 0, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩),
        funext fun z ↦ by rw [Subsingleton.elim z 0]⟩
      rw [Set.mem_toFinset, (H k).mem_metricBall_iff, SimpleGraph.edist_comm]
      exact hi
    have hcard_le : (fiberCard (M := V k) negOuterF (fun r ↦ a_rep r k)) ≤ B_k.card := by
      rw [fiberCard_def]
      refine (Set.ncard_le_ncard hsub ((Finset.finite_toSet B_k).image _)).trans ?_
      exact (Set.ncard_image_le (Finset.finite_toSet B_k)).trans_eq (Set.ncard_coe_finset B_k)
    have hball_sum : B_k.card ≤ ∑ _i : Fin m, (d k + 1) ^ K := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      exact (H k).ncard_metricBall_le (fun v ↦ ((hreg k) v).le) (a_rep i k) K
    have hpow : m * (d k + 1) ^ K ≤ m * 2 ^ K * (d k) ^ K := by
      have h1 : d k + 1 ≤ 2 * d k := by omega
      calc m * (d k + 1) ^ K ≤ m * (2 * d k) ^ K :=
            Nat.mul_le_mul_left m (Nat.pow_le_pow_left h1 K)
        _ = m * 2 ^ K * (d k) ^ K := by rw [mul_pow, mul_assoc]
    have hnat : fiberCard (M := V k) negOuterF (fun r ↦ a_rep r k) ≤ c * (d k) ^ K := by
      calc fiberCard (M := V k) negOuterF (fun r ↦ a_rep r k)
          ≤ ∑ _i : Fin m, (d k + 1) ^ K := hcard_le.trans hball_sum
        _ = m * (d k + 1) ^ K := by simp
        _ ≤ c * (d k) ^ K := hpow
    have hint : (fiberCard (M := V k) negOuterF (fun r ↦ a_rep r k) : ℤ) ≤
        (c : ℤ) * (d k : ℤ) ^ K := by
      exact_mod_cast hnat
    simpa [P_bound, MvPolynomial.eval_monomial] using hint
  have hq_deg0 := degreeOf_zero_eq_zero_of_bound hF hP_zero hev_nonneg hev_ub
  obtain ⟨_, hdeg, hlc⟩ := leadingPairDeg_X_zero_sub_of_degreeOf_zero_eq_zero hq_deg0
  refine ⟨MvPolynomial.X 0 - q, ?_, hdeg, hlc⟩
  rw [evalNonstdPoly_sub, evalNonstdPoly_X_zero, ← hq]
  rw [nonstdCardDist_cast, nonstdCardDist_cast, nonstdAlpha_def, toFilterGerm_def,
    toFilterGerm_def, toFilterGerm_def, ← Filter.Germ.coe_sub, ← toFilterGerm_def,
    ← toFilterGerm_def, toFilterGerm_eq_iff]
  refine Eventually.of_forall fun k ↦ ?_
  have hpart : ∀ x : Fin 1 → V k, ∃! j : Fin 2,
      (![outerDistFormula m K, negOuterF] j).Realize
        (Sum.elim x (fun r ↦ a_rep r k)) := fun x ↦ by
    by_cases hx : (outerDistFormula m K).Realize (Sum.elim x (fun r ↦ a_rep r k))
    · refine ⟨0, hx, fun j hj ↦ ?_⟩
      fin_cases j
      · rfl
      · exact False.elim ((Formula.realize_not.mp hj) hx)
    · refine ⟨1, Formula.realize_not.mpr hx, fun j hj ↦ ?_⟩
      fin_cases j
      · exact False.elim (hx hj)
      · rfl
  have htop_sum := fiberCard_top_sum_partition (M := V k)
    ![outerDistFormula m K, negOuterF] (fun r ↦ a_rep r k) hpart
  simp only [Nat.card_eq_fintype_card, pow_one, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at htop_sum
  dsimp only [Pi.sub_apply]
  omega

private noncomputable def avoidBranchPoly (d₀ ℓ : ℕ) : MvPolynomial (Fin 2) ℤ :=
  if ℓ = 0 then 1
  else (MvPolynomial.X 1 - MvPolynomial.C (d₀ : ℤ)) * (MvPolynomial.X 1 - 1) ^ (ℓ - 1)

private lemma leadingPairDeg_avoidBranchPoly_all (d₀ ℓ : ℕ) :
    avoidBranchPoly d₀ ℓ ≠ 0 ∧
      leadingPairDeg (avoidBranchPoly d₀ ℓ) = (0, ℓ) ∧
      leadingCoeffLex (avoidBranchPoly d₀ ℓ) = 1 := by
  by_cases h0 : ℓ = 0
  · subst h0; simp only [avoidBranchPoly, ↓reduceIte]
    exact ⟨one_ne_zero, leadingPairDeg_C one_ne_zero⟩
  · simp only [avoidBranchPoly, h0, ↓reduceIte]
    exact leadingPairDeg_avoidBranchPoly (d₀ : ℤ) (Nat.pos_of_ne_zero h0)

private noncomputable def sphDistFormula {s : ℕ} (i_c : Fin s) (dist_c : Fin s → ℕ) (ℓ : ℕ) :
    distLang.Formula (Fin 1 ⊕ Fin s) :=
  if ℓ = 0 then Term.equal (.var (.inl 0)) (.var (.inr i_c))
  else distAtomFormula ℓ (.var (.inl 0)) (.var (.inr i_c)) ⊓
    Formula.iInf fun j : Fin s ↦
      distAtomFormula (ℓ + dist_c j) (.var (.inl 0)) (.var (.inr j))

private lemma realize_sphDistFormula_iff {W : Type*} (G : SimpleGraph W) (hG : G.IsAcyclic)
    {C : Set W} (hconv : convClosure G C = C) {c : W} (hc : c ∈ C) (ℓ : ℕ)
    {s : ℕ} (u : Fin s → W) (hu_mem : ∀ j, u j ∈ C) (hu_le : ∀ j, G.edist c (u j) ≤ ℓ)
    (hu_cov : ∀ v ∈ C, G.edist c v ≤ ℓ → ∃ j : Fin s, u j = v)
    {i_c : Fin s} (hic : u i_c = c) {dist_c : Fin s → ℕ}
    (hdist_c : ∀ j : Fin s, G.dist c (u j) = dist_c j) (x : Fin 1 → W) :
    @Formula.Realize distLang W (distStructure G) (Fin 1 ⊕ Fin s)
        (sphDistFormula i_c dist_c ℓ) (Sum.elim x u) ↔
      x 0 ∈ G.avoidBranchSphere c ℓ C := by
  let _ : distLang.Structure W := distStructure G
  by_cases h0 : ℓ = 0
  · subst h0
    simp only [sphDistFormula, ↓reduceIte, Formula.realize_equal, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, hic, avoidBranchSphere_zero, Set.mem_singleton_iff]
  · simp only [sphDistFormula, h0, ↓reduceIte, Formula.realize_inf, Formula.realize_iInf,
      realize_distAtomFormula, Term.realize_var, Sum.elim_inl, Sum.elim_inr, hic]
    have hed_coe : ∀ {w₁ w₂ : W}, G.edist w₁ w₂ < ⊤ → G.edist w₁ w₂ = (G.dist w₁ w₂ : ℕ∞) :=
      fun h ↦ (exists_walk_of_edist_ne_top h.ne).elim fun w _ ↦ w.reachable.coe_dist_eq_edist.symm
    refine ⟨fun ⟨hxc, hall⟩ ↦ ?_, fun hx ↦ ?_⟩
    · refine (edist_and_pathSet_inter_iff_mem_avoidBranchSphere hG hc ℓ).mp ⟨hxc, ?_⟩
      ext v; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hvp, hvC⟩ ↦ ?_, fun hvc ↦ ?_⟩
      · have hsplit := (pathSet_split_of_mem hG hvp).1
        have hlt_cv : G.edist c v < ⊤ := by
          rw [SimpleGraph.edist_comm]
          exact lt_of_le_of_lt le_add_self (hsplit.symm ▸ hxc ▸ ENat.natCast_lt_top ℓ)
        have hcv_le : G.edist c v ≤ ℓ := by
          rw [SimpleGraph.edist_comm]; exact le_add_self.trans (hsplit.symm ▸ hxc).le
        obtain ⟨j, hj⟩ := hu_cov v hvC hcv_le
        have hj_real := hall j
        rw [← hdist_c j, hj] at hj_real
        have hxv_lt : G.edist (x 0) v < ⊤ := hj_real ▸ ENat.natCast_lt_top _
        have hvc_lt : G.edist v c < ⊤ := by rwa [SimpleGraph.edist_comm]
        rw [hed_coe hxv_lt, hed_coe hvc_lt, hxc, ← Nat.cast_add, Nat.cast_inj] at hsplit
        have hxvn : G.dist (x 0) v = ℓ + G.dist c v := Nat.cast_injective
          ((hed_coe hxv_lt).symm.trans hj_real)
        rw [hxvn, @SimpleGraph.dist_comm _ G c v] at hsplit
        have hvc0 : G.dist v c = 0 := by omega
        exact edist_eq_zero_iff.mp ((hed_coe hvc_lt).trans (by rw [hvc0, Nat.cast_zero]))
      · rw [hvc]
        exact ⟨right_mem_pathSet_of_edist_lt_top (hxc ▸ ENat.natCast_lt_top ℓ), hc⟩
    · obtain ⟨hcx, hinter⟩ := (edist_and_pathSet_inter_iff_mem_avoidBranchSphere hG hc ℓ).mpr hx
      refine ⟨hcx, fun j ↦ ?_⟩
      have hadd := edist_eq_add_of_pathSet_inter_eq_singleton hG hconv hc
        (hcx ▸ ENat.natCast_lt_top ℓ) hinter (u j) (hu_mem j)
      have hlt_cj : G.edist c (u j) < ⊤ := lt_of_le_of_lt (hu_le j) (ENat.natCast_lt_top ℓ)
      rw [hadd, hcx, hed_coe hlt_cj, hdist_c j, Nat.cast_add]

private lemma length_eq_dist_of_isPath' {W : Type*} {G : SimpleGraph W} (hG : G.IsAcyclic)
    {a b : W} {p : G.Walk a b} (hp : p.IsPath) : p.length = G.dist a b := by
  obtain ⟨q, hq, hqd⟩ := p.reachable.exists_path_of_dist
  exact (congrArg (Walk.length ∘ Subtype.val)
    ((hG.subsingleton_path a b).elim ⟨p, hp⟩ ⟨q, hq⟩)).trans hqd

private lemma walk_of_adj_fin_chain {W : Type*} (G : SimpleGraph W) :
    ∀ (n : ℕ) (f : Fin (n + 1) → W),
      (∀ t : Fin n, G.Adj (f t.castSucc) (f t.succ)) →
      ∃ w : G.Walk (f 0) (f (Fin.last n)), w.length = n ∧ ∀ v ∈ w.support, v ∈ Set.range f
  | 0, f, _ => ⟨.nil, rfl, fun v hv ↦ by
      rw [Walk.support_nil, List.mem_singleton] at hv
      exact hv ▸ ⟨0, rfl⟩⟩
  | n + 1, f, hadj => by
    let f' : Fin (n + 1) → W := fun t ↦ f t.succ
    have hadj' : ∀ t : Fin n, G.Adj (f' t.castSucc) (f' t.succ) := fun t ↦ by
      simpa [f'] using hadj t.succ
    obtain ⟨w, hw_len, hw_supp⟩ := walk_of_adj_fin_chain G n f' hadj'
    have h0 : G.Adj (f 0) (f' 0) := hadj 0
    refine ⟨Walk.cons h0 w, by rw [Walk.length_cons, hw_len], fun v hv ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hvw
    · exact ⟨0, rfl⟩
    · obtain ⟨t, rfl⟩ := hw_supp v hvw
      exact ⟨t.succ, rfl⟩

private lemma sphDistFormula_counting {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U)
    {C : Set ((U : Filter ℕ).Product V)} (hconv : convClosure (ultraproductGraph H U) C = C)
    {c : (U : Filter ℕ).Product V} (hc : c ∈ C) (ℓ : ℕ)
    {s : ℕ} (u : Fin s → (U : Filter ℕ).Product V) (hu_inj : Function.Injective u)
    (hu_mem : ∀ j, u j ∈ C) (hu_le : ∀ j, (ultraproductGraph H U).edist c (u j) ≤ ℓ)
    (hu_cov : ∀ v ∈ C, (ultraproductGraph H U).edist c v ≤ ℓ → ∃ j : Fin s, u j = v)
    {i_c : Fin s} (hic : u i_c = c) {dist_c : Fin s → ℕ}
    (hdist_c : ∀ j : Fin s, (ultraproductGraph H U).dist c (u j) = dist_c j) :
    let G := ultraproductGraph H U
    let d₀ := (G.neighborSet c ∩ C).ncard
    nonstdCardDist H U (sphDistFormula i_c dist_c ℓ) u =
      evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (avoidBranchPoly d₀ ℓ) := by
  classical
  dsimp only
  let G := ultraproductGraph H U
  let M := (U : Filter ℕ).Product V
  let d₀ := (G.neighborSet c ∩ C).ncard
  let _ : ∀ k, Nonempty (V k) := (isForestUltraproduct_iff.mp hF).1
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  obtain ⟨u_rep, hu_rep⟩ := exists_cast_rep_tuple_one U u
  by_cases h0 : ℓ = 0
  · subst h0
    rw [hu_rep, nonstdCardDist_cast, evalNonstdPoly_eq_germ, toFilterGerm_eq_iff]
    refine Eventually.of_forall fun k ↦ ?_
    have hset : (Finset.univ.filter fun x : Fin 1 → V k ↦
        (sphDistFormula i_c dist_c 0).Realize (Sum.elim x (fun j ↦ u_rep j k))) =
        {fun _ ↦ u_rep i_c k} := by
      ext x
      simp only [sphDistFormula, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
        Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        Finset.mem_singleton]
      exact ⟨fun h ↦ funext fun z ↦ by rw [Subsingleton.elim z 0]; exact h,
        fun h ↦ congrFun h 0⟩
    dsimp only
    let S0 : Finset (Fin 1 → V k) := Finset.univ.filter fun x : Fin 1 → V k ↦
      (sphDistFormula i_c dist_c 0).Realize (Sum.elim x (fun j ↦ u_rep j k))
    rw [fiberCard_def, Nat.card_eq_fintype_card,
      Fintype.card_of_subtype S0 (fun _ ↦ by simp [S0])]
    dsimp only [S0]
    rw [hset, Finset.card_singleton]
    simp [avoidBranchPoly]
  · have hℓ : 1 ≤ ℓ := Nat.pos_of_ne_zero h0
    have hG : G.IsAcyclic := ((model_T_infty_iff G).mp hF.model_T_infty).1
    have hed_coe : ∀ {w₁ w₂ : M}, G.edist w₁ w₂ < ⊤ → G.edist w₁ w₂ = (G.dist w₁ w₂ : ℕ∞) :=
      fun h ↦ (exists_walk_of_edist_ne_top h.ne).elim fun w _ ↦ w.reachable.coe_dist_eq_edist.symm
    have hdist_ed : ∀ j : Fin s, G.edist c (u j) = (dist_c j : ℕ∞) := fun j ↦ by
      rw [hed_coe (lt_of_le_of_lt (hu_le j) (ENat.natCast_lt_top ℓ)), hdist_c j]
    have hd_le_ℓ : ∀ j : Fin s, dist_c j ≤ ℓ := fun j ↦ by
      have := hu_le j
      rw [hdist_ed j] at this
      exact Nat.cast_le.mp this
    have hd₀_eq : d₀ = (Finset.univ.filter fun j : Fin s ↦ dist_c j = 1).card := by
      have himg : u '' {j : Fin s | dist_c j = 1} = G.neighborSet c ∩ C := by
        ext w
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_neighborSet]
        constructor
        · rintro ⟨j, hj1, rfl⟩
          refine ⟨edist_eq_one_iff_adj.mp ?_, hu_mem j⟩
          rw [hdist_ed j, hj1, Nat.cast_one]
        · rintro ⟨hadj, hwC⟩
          have hcw1 : G.edist c w = 1 := edist_eq_one_iff_adj.mpr hadj
          obtain ⟨j, hj⟩ := hu_cov w hwC (hcw1.symm ▸ (by exact_mod_cast hℓ))
          refine ⟨j, ?_, hj⟩
          have hed1 : (dist_c j : ℕ∞) = 1 := by rw [← hdist_ed j, hj, hcw1]
          exact Nat.cast_injective hed1
      have hcard := hu_inj.injOn.ncard_image (s := {j : Fin s | dist_c j = 1})
      rw [himg] at hcard
      change d₀ = _ at hcard
      have hset_eq : ((Finset.univ.filter fun j : Fin s ↦ dist_c j = 1) : Set (Fin s)) =
          {j : Fin s | dist_c j = 1} := by ext j; simp
      rw [← Set.ncard_coe_finset, hset_eq, ← hcard]
    have hpath_step : ∀ j : Fin s, ∃ idx : Fin (dist_c j + 1) → Fin s,
        idx 0 = i_c ∧ idx (Fin.last (dist_c j)) = j ∧
        ∀ t : Fin (dist_c j), G.Adj (u (idx t.castSucc)) (u (idx t.succ)) := fun j ↦ by
      have hcj_lt : G.edist c (u j) < ⊤ :=
        lt_of_le_of_lt (hu_le j) (ENat.natCast_lt_top ℓ)
      obtain ⟨p, hp, _⟩ := existsUnique_isPath_of_edist_lt_top hG hcj_lt
      have hplen : p.length = dist_c j := by
        rw [length_eq_dist_of_isPath' hG hp, hdist_c j]
      have hget : ∀ t : Fin (dist_c j + 1), ∃ i : Fin s, u i = p.getVert t.1 := fun t ↦ by
        have hmem_p : p.getVert t.1 ∈ pathSet G c (u j) := by
          rw [mem_pathSet_iff]; exact ⟨p, hp, p.getVert_mem_support t.1⟩
        have hmem_C : p.getVert t.1 ∈ C :=
          hconv ▸ mem_convClosure_iff.mpr ⟨c, hc, u j, hu_mem j, hmem_p⟩
        have hle_ℓ : G.edist c (p.getVert t.1) ≤ ℓ := by
          have hsp := (pathSet_split_of_mem hG hmem_p).1
          exact (le_self_add.trans hsp.le).trans (hu_le j)
        exact hu_cov _ hmem_C hle_ℓ
      let idx : Fin (dist_c j + 1) → Fin s := fun t ↦
        if ht0 : t.1 = 0 then i_c
        else if htl : t.1 = dist_c j then j
        else Classical.choose (hget t)
      have hidx_val : ∀ t : Fin (dist_c j + 1), u (idx t) = p.getVert t.1 := fun t ↦ by
        dsimp only [idx]
        split_ifs with ht0 htl
        · rw [ht0, Walk.getVert_zero, hic]
        · rw [htl, ← hplen, Walk.getVert_length]
        · exact Classical.choose_spec (hget t)
      refine ⟨idx, ?_, ?_, fun t ↦ ?_⟩
      · simp [idx]
      · simp only [idx, Fin.val_last]
        split_ifs with hz
        · have hj_eq : u j = c :=
            edist_eq_zero_iff.mp (by rw [← SimpleGraph.edist_comm, hdist_ed j, hz, Nat.cast_zero])
          exact (hu_inj (hj_eq.trans hic.symm)).symm
        · rfl
      · have h_adj_p : G.Adj (p.getVert t.1) (p.getVert (t.1 + 1)) :=
          p.adj_getVert_succ (by omega)
        simpa only [Fin.val_castSucc, Fin.val_succ, hidx_val t.castSucc, hidx_val t.succ]
          using h_adj_p
    let step : ∀ j : Fin s, Fin (dist_c j + 1) → Fin s := fun j ↦
      Classical.choose (hpath_step j)
    have hstep_spec : ∀ j : Fin s,
        step j 0 = i_c ∧ step j (Fin.last (dist_c j)) = j ∧
        ∀ t : Fin (dist_c j), G.Adj (u (step j t.castSucc)) (u (step j t.succ)) := fun j ↦
      Classical.choose_spec (hpath_step j)
    let cond₁ : distLang.Formula (Fin s) := Formula.iInf fun p : Fin s × Fin s ↦
      if p.1 ≠ p.2 then ∼(Term.equal (.var p.1) (.var p.2)) else ⊤
    let cond₂ : distLang.Formula (Fin s) :=
      Formula.iInf fun j : Fin s ↦ distAtomFormula (dist_c j) (.var i_c) (.var j)
    let cond₃ : distLang.Formula (Fin s) := Formula.iInf fun j : Fin s ↦
      Formula.iInf fun t : Fin (dist_c j) ↦
        distAtomFormula 1 (.var (step j t.castSucc)) (.var (step j t.succ))
    let condF : distLang.Formula (Fin s) := cond₁ ⊓ cond₂ ⊓ cond₃
    have hcond_M : @Formula.Realize distLang M (distStructure G) (Fin s) condF u := by
      let _ : distLang.Structure M := distStructure G
      change (cond₁ ⊓ cond₂ ⊓ cond₃).Realize u
      rw [Formula.realize_inf, Formula.realize_inf]
      refine ⟨⟨Formula.realize_iInf.mpr fun p ↦ ?_, Formula.realize_iInf.mpr fun j ↦ ?_⟩,
        Formula.realize_iInf.mpr fun j ↦ Formula.realize_iInf.mpr fun t ↦ ?_⟩
      · split_ifs with hne
        · simp [Formula.realize_not, Term.realize_var, hu_inj.ne hne]
        · simp
      · simp only [realize_distAtomFormula, Term.realize_var, hic, hdist_ed j]
      · simp only [realize_distAtomFormula, Term.realize_var]
        exact edist_eq_one_iff_adj.mpr ((hstep_spec j).2.2 t)
    have hcond_U : @Formula.Realize distLang M
        (@Ultraproduct.structure ℕ V U distLang (fun k ↦ distStructure (H k))) (Fin s) condF
        (fun j ↦ (u_rep j : M)) := by
      rw [← hF.model_T_infty_dist.1, ← hu_rep]; exact hcond_M
    have hev_cond := (Ultraproduct.realize_formula_cast (M := V) (u := U) condF u_rep).mp hcond_U
    have hreg := (isForestUltraproduct_iff.mp hF).2.1
    have hd_ge := (isForestUltraproduct_iff.mp hF).2.2.2.1 (max 1 d₀)
    have hg_ge := (isForestUltraproduct_iff.mp hF).2.2.2.2 (4 * ℓ + 2)
    rw [hu_rep, nonstdCardDist_cast, evalNonstdPoly_eq_germ, toFilterGerm_eq_iff]
    refine (hev_cond.and (hd_ge.and hg_ge)).mono fun k ⟨hk_cond, hk_d, hk_g⟩ ↦ ?_
    change (cond₁ ⊓ cond₂ ⊓ cond₃).Realize (fun j ↦ u_rep j k) at hk_cond
    rw [Formula.realize_inf, Formula.realize_inf] at hk_cond
    have hk_inj : Function.Injective (fun j : Fin s ↦ u_rep j k) := fun i j hij ↦ by
      by_contra hne
      have hnot := Formula.realize_iInf.mp hk_cond.1.1 (i, j)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h, Formula.realize_not,
        Formula.realize_equal, Term.realize_var, Term.realize_var] at hnot
      exact hnot hij
    have hk_dist : ∀ j : Fin s, (H k).edist (u_rep i_c k) (u_rep j k) = (dist_c j : ℕ∞) :=
      fun j ↦ by
        simpa [realize_distAtomFormula, Term.realize_var] using
          Formula.realize_iInf.mp hk_cond.1.2 j
    have hk_adj : ∀ (j : Fin s) (t : Fin (dist_c j)),
        (H k).Adj (u_rep (step j t.castSucc) k) (u_rep (step j t.succ) k) := fun j t ↦
      edist_eq_one_iff_adj.mp <| by
        simpa [realize_distAtomFormula, Term.realize_var] using
          Formula.realize_iInf.mp (Formula.realize_iInf.mp hk_cond.2 j) t
    let c_k : V k := u_rep i_c k
    let S_k : Set (V k) := Set.range (fun j : Fin s ↦ u_rep j k)
    have hS_k_geod : ∀ a ∈ S_k, ∃ q : (H k).Walk a c_k,
        q.IsPath ∧ q.length = (H k).dist a c_k ∧ q.length ≤ ℓ ∧ ∀ v ∈ q.support, v ∈ S_k := by
      rintro a ⟨j, rfl⟩
      obtain ⟨w₀, hw_len, hw_supp⟩ := walk_of_adj_fin_chain (H k) (dist_c j)
        (fun t ↦ u_rep (step j t) k) (hk_adj j)
      let w := w₀.copy (congrArg (fun t ↦ u_rep t k) (hstep_spec j).1)
        (congrArg (fun t ↦ u_rep t k) (hstep_spec j).2.1)
      let q := w.reverse.bypass
      have hq : q.IsPath := w.reverse.bypass_isPath
      have hq_le : q.length ≤ dist_c j :=
        (w.reverse.length_bypass_le_length).trans_eq
          (by rw [Walk.length_reverse, Walk.length_copy, hw_len])
      have hdist_jk : (H k).dist (u_rep j k) c_k = dist_c j := by
        rw [@SimpleGraph.dist_comm _ (H k) (u_rep j k) c_k]
        exact Nat.cast_injective ((q.reverse.reachable.coe_dist_eq_edist).trans (hk_dist j))
      have hq_dist : q.length = (H k).dist (u_rep j k) c_k :=
        le_antisymm (hdist_jk ▸ hq_le) ((H k).dist_le q)
      refine ⟨q, hq, hq_dist, hq_le.trans (hd_le_ℓ j), fun v hv ↦ ?_⟩
      have hv_rev := w.reverse.support_bypass_subset_support hv
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hv_rev
      obtain ⟨t, rfl⟩ := hw_supp v hv_rev
      exact ⟨step j t, rfl⟩
    have hset_eq : {x : Fin 1 → V k |
        (sphDistFormula i_c dist_c ℓ).Realize (Sum.elim x (fun j ↦ u_rep j k))} =
        (fun y : V k ↦ (fun _ : Fin 1 ↦ y)) '' (H k).avoidBranchSphere c_k ℓ S_k := by
      ext x
      simp only [Set.mem_ofPred_eq, sphDistFormula, h0, ↓reduceIte, Formula.realize_inf,
        Formula.realize_iInf, realize_distAtomFormula, Term.realize_var, Sum.elim_inl,
        Sum.elim_inr, Set.mem_image]
      constructor
      · rintro ⟨hxc, hall⟩
        refine ⟨x 0, ?_, funext fun z ↦ by rw [Subsingleton.elim z 0]⟩
        have hcx : (H k).edist c_k (x 0) = ℓ := by rwa [SimpleGraph.edist_comm]
        obtain ⟨w, hw⟩ := (H k).exists_walk_of_edist_eq_coe hcx
        let p := w.bypass
        have hp : p.IsPath := w.bypass_isPath
        have hplen : p.length = ℓ :=
          le_antisymm (hw ▸ w.length_bypass_le_length) (Nat.cast_le.mp (hcx ▸ (H k).edist_le p))
        refine (H k).mem_avoidBranchSphere_iff.mpr ⟨hcx, p, hp, hplen, fun v hv hvS ↦ ?_⟩
        obtain ⟨j, rfl⟩ := hvS
        let p₂ := p.dropUntil (u_rep j k) hv
        have hlen_sum : (p.takeUntil (u_rep j k) hv).length + p₂.length = ℓ := by
          rw [← Walk.length_append, Walk.take_spec p hv, hplen]
        have hvx_le : (H k).edist (u_rep j k) (x 0) ≤ p₂.length := p₂.edist_le
        have hxv_eq := hall j
        rw [SimpleGraph.edist_comm, hxv_eq, Nat.cast_le] at hvx_le
        have hdj0 : dist_c j = 0 := by omega
        have hed0 : (H k).edist c_k (u_rep j k) = 0 := by rw [hk_dist j, hdj0, Nat.cast_zero]
        exact (edist_eq_zero_iff.mp hed0).symm
      · rintro ⟨y, hy, rfl⟩
        dsimp only
        have hadd := (H k).edist_eq_edist_add_of_mem_avoidBranchSphere hS_k_geod hy
          (le_trans (by exact_mod_cast (by omega : 2 * (ℓ + ℓ) + 1 ≤ 4 * ℓ + 2)) hk_g)
        refine ⟨?_, fun j ↦ ?_⟩
        · rw [SimpleGraph.edist_comm]
          exact ((H k).mem_avoidBranchSphere_iff.mp hy).1
        · rw [SimpleGraph.edist_comm, hadd (u_rep j k) ⟨j, rfl⟩,
            SimpleGraph.edist_comm, hk_dist j, ← Nat.cast_add, add_comm]
    have hcard_eq : fiberCard (M := V k) (sphDistFormula i_c dist_c ℓ) (fun j ↦ u_rep j k) =
        ((H k).avoidBranchSphere c_k ℓ S_k).ncard := by
      rw [fiberCard_def, hset_eq]
      exact Set.ncard_image_of_injective _ fun y₁ y₂ h ↦ congrFun h 0
    have hnc_sph := (H k).ncard_avoidBranchSphere_eq (hreg k) hℓ
      (le_trans (by exact_mod_cast (by omega : 2 * ℓ + 2 ≤ 4 * ℓ + 2)) hk_g)
      (fun a ha _ ↦ let ⟨q, hq, hqd, _, hqS⟩ := hS_k_geod a ha; ⟨q, hq, hqd, hqS⟩)
    have hnb_eq : ((H k).neighborSet c_k ∩ S_k).ncard = d₀ := by
      have himg : (fun j : Fin s ↦ u_rep j k) '' {j : Fin s | dist_c j = 1} =
          (H k).neighborSet c_k ∩ S_k := by
        ext w
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_neighborSet]
        constructor
        · rintro ⟨j, hj1, rfl⟩
          refine ⟨edist_eq_one_iff_adj.mp ?_, j, rfl⟩
          rw [hk_dist j, hj1, Nat.cast_one]
        · rintro ⟨hadj, j, rfl⟩
          refine ⟨j, ?_, rfl⟩
          have hed1 : (dist_c j : ℕ∞) = 1 := by
            rw [← hk_dist j, edist_eq_one_iff_adj.mpr hadj]
          exact Nat.cast_injective hed1
      have hcard := hk_inj.injOn.ncard_image (s := {j : Fin s | dist_c j = 1})
      rw [himg] at hcard
      have hset_eq : ((Finset.univ.filter fun j : Fin s ↦ dist_c j = 1) : Set (Fin s)) =
          {j : Fin s | dist_c j = 1} := by ext j; simp
      rw [hcard, ← hset_eq, Set.ncard_coe_finset, ← hd₀_eq]
    dsimp only
    rw [hcard_eq, hnc_sph, hnb_eq]
    have hd_d₀ : d₀ ≤ d k := le_trans (le_max_right 1 d₀) hk_d
    have hd_1 : 1 ≤ d k := le_trans (le_max_left 1 d₀) hk_d
    dsimp only [avoidBranchPoly]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hd_d₀,
      Nat.cast_sub hd_1]
    simp only [map_mul, map_sub, map_pow, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rfl

private lemma hasOrdMorleyRankIn_of_iff_avoidBranchSphere {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U)
    {C : Set ((U : Filter ℕ).Product V)} (hC : C.Finite)
    (hconv : convClosure (ultraproductGraph H U) C = C)
    {c : (U : Filter ℕ).Product V} (hc : c ∈ C) (ℓ : ℕ)
    (χ : distLang[[(U : Filter ℕ).Product V]].Formula (Fin 1))
    (hiff : ∀ x : Fin 1 → (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U)
      χ.Realize x) ↔ x 0 ∈ (ultraproductGraph H U).avoidBranchSphere c ℓ C) :
    let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
      distStructure (ultraproductGraph H U)
    χ.HasOrdMorleyRankIn ((U : Filter ℕ).Product V) (ℓ : Ordinal.{0}) := by
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : Language.graph.Structure M := G.structure
  let _ : distLang.Structure M := distStructure G
  let _ : Nonempty M := (hF.infinite).nonempty
  have hG : G.IsAcyclic := ((model_T_infty_iff G).mp hF.model_T_infty).1
  have hSat_d : distLang.IsTypeSaturated M ℵ₁ := isTypeSaturated_dist_of_isForestUltraproduct hF
  have hSat_g : Language.graph.IsTypeSaturated M ℵ₁ :=
    (isTypeSaturated_graph_iff_distLang G rfl rfl ℵ₁).mpr hSat_d
  have hC_card : #C < ℵ₁ := by
    have : Finite ↥C := hC.to_subtype
    exact (Cardinal.lt_aleph0_of_finite ↥C).trans (by simp)
  let ψ : Language.graph[[M]].Formula (Fin 1) :=
    (avoidBranchSphereFormula G C hC c hc ℓ).toAmbient
  have hψ_iff : ∀ x : Fin 1 → M, ψ.Realize x ↔ x 0 ∈ G.avoidBranchSphere c ℓ C := fun x ↦ by
    rw [Formula.realize_toAmbient, realize_avoidBranchSphereFormula_iff G hG hC hconv hc ℓ x]
  have hge : ψ.OrdMorleyRankGeIn M (ℓ : Ordinal.{0}) :=
    ordMorleyRankGeIn_avoidBranchSphere_T_infty G rfl hF.model_T_infty ℓ C hC hconv c hc
  have hnot : ¬ ψ.OrdMorleyRankGeIn M ((ℓ : Ordinal.{0}) + 1) := by
    intro hsucc
    rw [ordMorleyRankGeIn_iff_exists_type hSat_g Cardinal.aleph0_lt_aleph_one.le hC_card
      (avoidBranchSphereFormula G C hC c hc ℓ) ((ℓ : Ordinal.{0}) + 1)] at hsucc
    obtain ⟨b, hb_real, htp⟩ := hsucc
    rw [realize_avoidBranchSphereFormula_iff G hG hC hconv hc ℓ b] at hb_real
    obtain ⟨hed, hinter⟩ := (edist_and_pathSet_inter_iff_mem_avoidBranchSphere hG hc ℓ).mpr hb_real
    have hedSet : G.edistToSet (b 0) (convClosure G C) = ℓ := by
      rw [hconv]
      exact edistToSet_eq_of_pathSet_inter_eq_singleton hG hconv hc hed hinter
    have hbm : b = ![b 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    have hrank := hasSURank_and_hasTypeOrdMorleyRank_oneVar_T_infty G rfl hF.model_T_infty
      hSat_g Cardinal.aleph0_lt_aleph_one.le hC (b 0)
    rw [ordinalDist_of_coe hedSet] at hrank
    exact (hasTypeOrdMorleyRank_iff.mp hrank.2).2 (by rwa [← hbm])
  have hψ_rank : ψ.HasOrdMorleyRankIn M (ℓ : Ordinal.{0}) := by
    rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
      ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff]
    exact ⟨hge, hnot⟩
  exact (hasOrdMorleyRankIn_graph_iff_dist G rfl rfl
    (fun x ↦ (hψ_iff x).trans (hiff x).symm) (ℓ : Ordinal.{0})).mp hψ_rank

private lemma hasOrdMorleyRankIn_iSup_finset {L : Language.{uL, vL}} {M : Type wL}
    [L.Structure M] {α : Type*} {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → L[[M]].Formula α) (rk : ι → Ordinal.{0})
    (h : ∀ i ∈ s, (f i).HasOrdMorleyRankIn M (rk i)) :
    (Formula.iSup fun i : ↥s ↦ f i.1).HasOrdMorleyRankIn M (s.sup' hs rk) := by
  rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
    ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff,
    Formula.ordMorleyRankGeIn_iSup_iff, Formula.ordMorleyRankGeIn_iSup_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs rk
    refine ⟨⟨i₀, hi₀⟩, ?_⟩
    rw [heq]
    have hi := h i₀ hi₀
    rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
      ← Formula.ordMorleyRankGeIn_iff] at hi
    exact hi.1
  · rintro ⟨⟨i, hi_mem⟩, hi_succ⟩
    have hi := h i hi_mem
    rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
      ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff] at hi
    have hle : rk i + 1 ≤ s.sup' hs rk + 1 := add_le_add (Finset.le_sup' rk hi_mem) le_rfl
    exact hi.2 (hi_succ.anti_left hle)

private lemma realize_qf_distLang_congr_formula_of_edist_le {W : Type*} (G : SimpleGraph W)
    {m : ℕ} (ψ : distLang.Formula (Fin 1 ⊕ Fin m)) (hψ : ψ.IsQF)
    {a : Fin m → W} {x₁ x₂ : Fin 1 → W}
    (hed : ∀ i : Fin m, ∀ k ≤ distFormulaMaxK ψ,
      G.edist (x₁ 0) (a i) = k ↔ G.edist (x₂ 0) (a i) = k) :
    @Formula.Realize distLang W (distStructure G) (Fin 1 ⊕ Fin m) ψ (Sum.elim x₁ a) ↔
      @Formula.Realize distLang W (distStructure G) (Fin 1 ⊕ Fin m) ψ (Sum.elim x₂ a) := by
  let _ : distLang.Structure W := distStructure G
  simp only [Formula.Realize, Subsingleton.elim (default : Fin 0 → W) Fin.elim0]
  refine realize_qf_distLang_congr_of_edist_le G G ψ hψ (v := Sum.elim x₁ a) (xs := Fin.elim0)
    (v' := Sum.elim x₂ a) (xs' := Fin.elim0) fun u₁ u₂ k hk ↦ ?_
  rcases u₁ with (z₁ | i₁) | k₁ <;> rcases u₂ with (z₂ | i₂) | k₂
  · simp [Subsingleton.elim z₁ 0, Subsingleton.elim z₂ 0]
  · simp only [Sum.elim_inl, Sum.elim_inr, Subsingleton.elim z₁ 0]
    exact hed i₂ k hk
  · exact Fin.elim0 k₂
  · simp only [Sum.elim_inl, Sum.elim_inr, Subsingleton.elim z₂ 0,
      @SimpleGraph.edist_comm _ G (a i₁)]
    exact hed i₁ k hk
  · simp
  · exact Fin.elim0 k₂
  · exact Fin.elim0 k₁
  · exact Fin.elim0 k₁
  · exact Fin.elim0 k₁

private lemma qf_const_on_avoidBranchSphere {W : Type*} (G : SimpleGraph W) (hacyc : G.IsAcyclic)
    (hinf : ∀ v : W, (G.neighborSet v).Infinite) {m : ℕ} (ψ : distLang.Formula (Fin 1 ⊕ Fin m))
    (hψ : ψ.IsQF) (a : Fin m → W) {C : Set W} (hC_fin : C.Finite) (hconv : convClosure G C = C)
    (hA_sub : Set.range a ⊆ C) {c : W} (hc : c ∈ C) (ℓ : ℕ) :
    let _ : distLang.Structure W := distStructure G
    (∀ x : Fin 1 → W, x 0 ∈ G.avoidBranchSphere c ℓ C → ψ.Realize (Sum.elim x a)) ∨
      (∀ x : Fin 1 → W, x 0 ∈ G.avoidBranchSphere c ℓ C → ¬ ψ.Realize (Sum.elim x a)) := by
  let _ : distLang.Structure W := distStructure G
  obtain ⟨x₀, hx₀⟩ := nonempty_avoidBranchSphere_of_infinite_neighborSet hacyc hinf hC_fin c ℓ
  have hed_eq : ∀ {y : W}, y ∈ G.avoidBranchSphere c ℓ C → ∀ i : Fin m,
      G.edist y (a i) = (ℓ : ℕ∞) + G.edist c (a i) := fun {y} hy i ↦ by
    have hyc : G.edist y c = ℓ :=
      SimpleGraph.edist_comm.trans (G.mem_avoidBranchSphere_iff.mp hy).1
    have hadd := edist_eq_add_of_pathSet_inter_eq_singleton hacyc hconv hc
      (hyc ▸ ENat.natCast_lt_top _)
      ((edist_and_pathSet_inter_iff_mem_avoidBranchSphere hacyc hc ℓ).mpr hy).2
      (a i) (hA_sub ⟨i, rfl⟩)
    rw [hyc] at hadd
    exact hadd
  by_cases hψ₀ : ψ.Realize (Sum.elim (fun _ : Fin 1 ↦ x₀) a)
  · left; intro x hx
    refine (realize_qf_distLang_congr_formula_of_edist_le G ψ hψ
      (x₁ := fun _ ↦ x₀) (x₂ := x) fun i _ _ ↦ ?_).mp hψ₀
    rw [hed_eq hx₀ i, hed_eq hx i]
  · right; intro x hx hψx
    refine hψ₀ <| (realize_qf_distLang_congr_formula_of_edist_le G ψ hψ
      (x₁ := x) (x₂ := fun _ ↦ x₀) fun i _ _ ↦ ?_).mp hψx
    rw [hed_eq hx₀ i, hed_eq hx i]

private lemma qf_const_on_outerDist {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj] {d : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {m : ℕ}
    (ψ : distLang.Formula (Fin 1 ⊕ Fin m)) (hψ : ψ.IsQF)
    (a : Fin m → (U : Filter ℕ).Product V) :
    let M := (U : Filter ℕ).Product V
    let G := ultraproductGraph H U
    let _ : distLang.Structure M := distStructure G
    let K := distFormulaMaxK ψ
    (∀ x : Fin 1 → M, (outerDistFormula m K).Realize (Sum.elim x a) → ψ.Realize (Sum.elim x a)) ∨
      (∀ x : Fin 1 → M, (outerDistFormula m K).Realize (Sum.elim x a) →
        ¬ ψ.Realize (Sum.elim x a)) := by
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : distLang.Structure M := distStructure G
  let K := distFormulaMaxK ψ
  have hne_out : ∃ x₀ : Fin 1 → M, (outerDistFormula m K).Realize (Sum.elim x₀ a) := by
    have hrk := hasOrdMorleyRankIn_outerDistFormula hF K a
    rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
      ← Formula.ordMorleyRankGeIn_iff] at hrk
    have h0 := hrk.1.anti_left zero_le
    rw [Formula.ordMorleyRankGeIn_zero_iff] at h0
    obtain ⟨x₀, hx₀⟩ := h0
    exact ⟨x₀, by rwa [Formula.realize_instParam] at hx₀⟩
  obtain ⟨x₀, hx₀⟩ := hne_out
  by_cases hψ₀ : ψ.Realize (Sum.elim x₀ a)
  · left; intro x hx
    refine (realize_qf_distLang_congr_formula_of_edist_le G ψ hψ
      (x₁ := x₀) (x₂ := x) fun i k hk ↦ ?_).mp hψ₀
    have h1 := ((realize_outerDistFormula_iff G m K x₀ a).mp hx₀) i
    have h2 := ((realize_outerDistFormula_iff G m K x a).mp hx) i
    have hk' : (k : ℕ∞) ≤ K := Nat.cast_le.mpr hk
    exact ⟨fun he ↦ absurd (he ▸ hk') (not_le_of_gt h1),
      fun he ↦ absurd (he ▸ hk') (not_le_of_gt h2)⟩
  · right; intro x hx hψx
    refine hψ₀ <| (realize_qf_distLang_congr_formula_of_edist_le G ψ hψ
      (x₁ := x) (x₂ := x₀) fun i k hk ↦ ?_).mp hψx
    have h1 := ((realize_outerDistFormula_iff G m K x₀ a).mp hx₀) i
    have h2 := ((realize_outerDistFormula_iff G m K x a).mp hx) i
    have hk' : (k : ℕ∞) ≤ K := Nat.cast_le.mpr hk
    exact ⟨fun he ↦ absurd (he ▸ hk') (not_le_of_gt h2),
      fun he ↦ absurd (he ▸ hk') (not_le_of_gt h1)⟩

/-- **Theorem 6.2, case $k = 1$ (`distLang`)**: in any forest ultraproduct
`IsForestUltraproduct H d U`, every nonempty $1$-variable `distLang`-definable set `φ(x; a)`
with counting polynomial `p` satisfies `0 < leadingCoeffLex p` and
`HasOrdMorleyRankIn M ((ω * m) ⊕ n)`, where `(m, n) = leadingPairDeg p`. -/
theorem hasOrdMorleyRankIn_oneVar_of_isForestUltraproduct_dist {V : ℕ → Type*}
    [∀ k, Fintype (V k)] {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d : ℕ → ℕ} {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {m : ℕ}
    (φ : distLang.Formula (Fin 1 ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin 1 → (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U)
      (φ.instParam a).Realize x)) :
    0 < leadingCoeffLex p ∧
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U)
      (φ.instParam a).HasOrdMorleyRankIn ((U : Filter ℕ).Product V)
        (pairDegToOrdinal (leadingPairDeg p))) := by
  classical
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : distLang.Structure M := distStructure G
  let _ : ∀ k, Nonempty (V k) := (isForestUltraproduct_iff.mp hF).1
  obtain ⟨hacyc, hinf⟩ := (model_T_infty_iff G).mp hF.model_T_infty
  obtain ⟨ψ₀, (hψ : ψ₀.IsQF), hiff_T⟩ := qe_T_infty_dist.exists_isQF φ
  let ψ : distLang.Formula (Fin 1 ⊕ Fin m) := ψ₀
  have hiff_φψ : ∀ x : Fin 1 → M,
      φ.Realize (Sum.elim x a) ↔ ψ.Realize (Sum.elim x a) := fun x ↦
    BoundedFormula.realize_iff.mp (by
      have _ : M ⊨ T_infty_dist := hF.model_T_infty_dist.2
      exact Theory.ModelsBoundedFormula.realize_boundedFormula hiff_T M
        (v := Sum.elim x a) (xs := default))
  let K : ℕ := distFormulaMaxK ψ
  let A : Set M := Set.range a
  let C : Set M := convClosure G A
  have hC_fin : C.Finite := finite_convClosure hacyc (Set.finite_range a)
  have hconv : convClosure G C = C := convClosure_idem hacyc A
  let N_C := hC_fin.toFinset.card
  let e_C : Fin N_C ≃ ↥hC_fin.toFinset := (hC_fin.toFinset.equivFin).symm
  let cAll : Fin N_C → M := fun j ↦ (e_C j).1
  have hcAll_mem : ∀ j : Fin N_C, cAll j ∈ C := fun j ↦ hC_fin.mem_toFinset.mp (e_C j).2
  have hcAll_inj : Function.Injective cAll := fun i j hij ↦
    e_C.injective (Subtype.ext hij)
  have hcAll_cov : ∀ v ∈ C, ∃ j : Fin N_C, cAll j = v := fun v hv ↦
    ⟨e_C.symm ⟨v, hC_fin.mem_toFinset.mpr hv⟩, by simp [cAll]⟩
  let paramAll : Fin (m + N_C) → M := Sum.elim a cAll ∘ finSumFinEquiv.symm
  let liftA (θ : distLang.Formula (Fin 1 ⊕ Fin m)) : distLang.Formula (Fin 1 ⊕ Fin (m + N_C)) :=
    θ.relabel (Sum.map id (fun i ↦ finSumFinEquiv (Sum.inl i)))
  have hliftA_real (θ : distLang.Formula (Fin 1 ⊕ Fin m)) (x : Fin 1 → M) :
      (liftA θ).Realize (Sum.elim x paramAll) ↔ θ.Realize (Sum.elim x a) := by
    have hcomp : Sum.elim x paramAll ∘ Sum.map id (fun i ↦ finSumFinEquiv (Sum.inl i)) =
        Sum.elim x a := by
      ext (z | i) <;> simp [paramAll]
    dsimp only [liftA]
    rw [Formula.realize_relabel, hcomp]
  let I_in : Finset (Fin N_C × Fin (K + 1)) :=
    Finset.univ.filter fun q ↦ ∃ i : Fin m, G.edist (cAll q.1) (a i) + q.2.1 ≤ K
  have hsph_data : ∀ q : Fin N_C × Fin (K + 1),
      ∃ (s : ℕ) (u : Fin s → M) (idx_C : Fin s → Fin N_C) (i_c : Fin s) (dist_c : Fin s → ℕ),
        Function.Injective u ∧ (∀ j, u j = cAll (idx_C j)) ∧ (∀ j, u j ∈ C) ∧
        (∀ j, G.edist (cAll q.1) (u j) ≤ q.2.1) ∧
        (∀ v ∈ C, G.edist (cAll q.1) v ≤ q.2.1 → ∃ j : Fin s, u j = v) ∧
        u i_c = cAll q.1 ∧ (∀ j, G.dist (cAll q.1) (u j) = dist_c j) := fun q ↦ by
    let S_q : Set M := {v ∈ C | G.edist (cAll q.1) v ≤ q.2.1}
    have hS_fin : S_q.Finite := hC_fin.subset (Set.sep_subset C _)
    let e_S : Fin hS_fin.toFinset.card ≃ ↥hS_fin.toFinset := (hS_fin.toFinset.equivFin).symm
    let u : Fin hS_fin.toFinset.card → M := fun j ↦ (e_S j).1
    have hu_mem : ∀ j, u j ∈ C := fun j ↦ (hS_fin.mem_toFinset.mp (e_S j).2).1
    have hu_le : ∀ j, G.edist (cAll q.1) (u j) ≤ q.2.1 := fun j ↦
      (hS_fin.mem_toFinset.mp (e_S j).2).2
    let idx_C : Fin hS_fin.toFinset.card → Fin N_C := fun j ↦
      e_C.symm ⟨u j, hC_fin.mem_toFinset.mpr (hu_mem j)⟩
    have hc_mem_S : cAll q.1 ∈ S_q := ⟨hcAll_mem q.1, by simp⟩
    let i_c : Fin hS_fin.toFinset.card := e_S.symm ⟨cAll q.1, hS_fin.mem_toFinset.mpr hc_mem_S⟩
    refine ⟨hS_fin.toFinset.card, u, idx_C, i_c, fun j ↦ G.dist (cAll q.1) (u j),
      fun i j hij ↦ e_S.injective (Subtype.ext hij),
      fun j ↦ by simp [idx_C, cAll], hu_mem, hu_le,
      fun v hv hle ↦ ⟨e_S.symm ⟨v, hS_fin.mem_toFinset.mpr ⟨hv, hle⟩⟩, by simp [u]⟩,
      by simp [i_c, u], fun _ ↦ rfl⟩
  let sphS (q : Fin N_C × Fin (K + 1)) := (hsph_data q).choose
  let sphU (q : Fin N_C × Fin (K + 1)) : Fin (sphS q) → M := (hsph_data q).choose_spec.choose
  let sphIdx (q : Fin N_C × Fin (K + 1)) : Fin (sphS q) → Fin N_C :=
    (hsph_data q).choose_spec.choose_spec.choose
  let sphIc (q : Fin N_C × Fin (K + 1)) : Fin (sphS q) :=
    (hsph_data q).choose_spec.choose_spec.choose_spec.choose
  let sphDist (q : Fin N_C × Fin (K + 1)) : Fin (sphS q) → ℕ :=
    (hsph_data q).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hsph_spec (q : Fin N_C × Fin (K + 1)) :=
    (hsph_data q).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let sphAllForm (q : Fin N_C × Fin (K + 1)) : distLang.Formula (Fin 1 ⊕ Fin (m + N_C)) :=
    (sphDistFormula (sphIc q) (sphDist q) q.2.1).relabel
      (Sum.map id (fun j ↦ finSumFinEquiv (Sum.inr (sphIdx q j))))
  have hsphAll_real (q : Fin N_C × Fin (K + 1)) (x : Fin 1 → M) :
      (sphAllForm q).Realize (Sum.elim x paramAll) ↔
        x 0 ∈ G.avoidBranchSphere (cAll q.1) q.2.1 C := by
    have hspec := hsph_spec q
    have hcomp : Sum.elim x paramAll ∘ Sum.map id (fun j ↦ finSumFinEquiv (Sum.inr (sphIdx q j))) =
        Sum.elim x (sphU q) := by
      ext (z | j)
      · rfl
      · simp only [Sum.elim_inr, Function.comp_apply, Sum.map_inr, paramAll,
          Equiv.symm_apply_apply]
        exact (hspec.2.1 j).symm
    dsimp only [sphAllForm]
    rw [Formula.realize_relabel, hcomp]
    exact realize_sphDistFormula_iff G hacyc hconv (hcAll_mem q.1) q.2.1 (sphU q)
      hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2 x
  have hsph_const : ∀ q : Fin N_C × Fin (K + 1),
      (∀ x : Fin 1 → M, x 0 ∈ G.avoidBranchSphere (cAll q.1) q.2.1 C →
        ψ.Realize (Sum.elim x a)) ∨
      (∀ x : Fin 1 → M, x 0 ∈ G.avoidBranchSphere (cAll q.1) q.2.1 C →
        ¬ ψ.Realize (Sum.elim x a)) := fun q ↦
    qf_const_on_avoidBranchSphere G hacyc hinf ψ hψ a hC_fin hconv (subset_convClosure G A)
      (hcAll_mem q.1) q.2.1
  have houter_const := qf_const_on_outerDist hF ψ hψ a
  let pieceIdx := Option (Fin N_C × Fin (K + 1))
  let pieceAll : Finset pieceIdx := insert none (I_in.image some)
  let pieceForm : pieceIdx → distLang.Formula (Fin 1 ⊕ Fin (m + N_C))
    | none => liftA (outerDistFormula m K)
    | some q => sphAllForm q
  obtain ⟨p_out, hp_out_card, hp_out_deg, hp_out_lc⟩ := outerDistFormula_counting hF K a
  let piecePoly : pieceIdx → MvPolynomial (Fin 2) ℤ
    | none => p_out
    | some q => avoidBranchPoly (G.neighborSet (cAll q.1) ∩ C).ncard q.2.1
  let pieceRk : pieceIdx → Ordinal.{0}
    | none => ω
    | some q => (q.2.1 : Ordinal.{0})
  have hpiece_poly_props : ∀ j : pieceIdx,
      0 < leadingCoeffLex (piecePoly j) ∧
      pairDegToOrdinal (leadingPairDeg (piecePoly j)) = pieceRk j ∧
      nonstdCardDist H U (pieceForm j) paramAll =
        evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (piecePoly j) ∧
      ((pieceForm j).instParam paramAll).HasOrdMorleyRankIn M (pieceRk j) := fun j ↦ by
    cases j with
    | none =>
      refine ⟨hp_out_lc.symm ▸ by decide, ?_, ?_, ?_⟩
      · simp [piecePoly, pieceRk, hp_out_deg, pairDegToOrdinal_apply]
      · rw [← hp_out_card]
        exact nonstdCardDist_congr_of_realize_iff hF (fun x ↦ hliftA_real (outerDistFormula m K) x)
      · have hrk := hasOrdMorleyRankIn_outerDistFormula hF K a
        rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
          ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff] at hrk ⊢
        have hc : ∀ x : Fin 1 → M,
            ((liftA (outerDistFormula m K)).instParam paramAll).Realize x ↔
              ((outerDistFormula m K).instParam a).Realize x := fun x ↦ by
          rw [Formula.realize_instParam, Formula.realize_instParam]
          exact hliftA_real (outerDistFormula m K) x
        exact ⟨(Formula.OrdMorleyRankGeIn.congr hc).mpr hrk.1,
          fun h ↦ hrk.2 ((Formula.OrdMorleyRankGeIn.congr hc).mp h)⟩
    | some q =>
      have hspec := hsph_spec q
      have hdeg := leadingPairDeg_avoidBranchPoly_all (G.neighborSet (cAll q.1) ∩ C).ncard q.2.1
      refine ⟨hdeg.2.2.symm ▸ by decide, ?_, ?_, ?_⟩
      · simp [piecePoly, pieceRk, hdeg.2.1, pairDegToOrdinal_apply, Ordinal.nadd_natCast]
      · have hcnt := sphDistFormula_counting hF hconv (hcAll_mem q.1) q.2.1 (sphU q) hspec.1
          hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2
        have hcongr := nonstdCardDist_congr_of_realize_iff hF (φ₁ := pieceForm (some q))
          (φ₂ := sphDistFormula (sphIc q) (sphDist q) q.2.1) (a₁ := paramAll) (a₂ := sphU q)
          fun x ↦ by
            dsimp only [pieceForm]
            rw [hsphAll_real q x]
            exact (realize_sphDistFormula_iff G hacyc hconv (hcAll_mem q.1) q.2.1 (sphU q)
              hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2.1 hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2 x).symm
        exact hcongr.trans hcnt
      · exact hasOrdMorleyRankIn_of_iff_avoidBranchSphere hF hC_fin hconv (hcAll_mem q.1) q.2.1 _
          fun x ↦ by rw [Formula.realize_instParam]; exact hsphAll_real q x
  have hdisj_sph : ∀ q₁ q₂ : Fin N_C × Fin (K + 1), q₁ ≠ q₂ →
      ∀ x : M, ¬ (x ∈ G.avoidBranchSphere (cAll q₁.1) q₁.2.1 C ∧
        x ∈ G.avoidBranchSphere (cAll q₂.1) q₂.2.1 C) := fun q₁ q₂ hne_q x ⟨hx₁, hx₂⟩ ↦ by
    obtain ⟨hed₁, hinter₁⟩ :=
      (edist_and_pathSet_inter_iff_mem_avoidBranchSphere hacyc (hcAll_mem q₁.1) q₁.2.1).mpr hx₁
    obtain ⟨hed₂, hinter₂⟩ :=
      (edist_and_pathSet_inter_iff_mem_avoidBranchSphere hacyc (hcAll_mem q₂.1) q₂.2.1).mpr hx₂
    have hs₁ :=
      edistToSet_eq_of_pathSet_inter_eq_singleton hacyc hconv (hcAll_mem q₁.1) hed₁ hinter₁
    have hs₂ :=
      edistToSet_eq_of_pathSet_inter_eq_singleton hacyc hconv (hcAll_mem q₂.1) hed₂ hinter₂
    have hℓ_eq : q₁.2.1 = q₂.2.1 := Nat.cast_injective (hs₁.symm.trans hs₂)
    have huniq := existsUnique_edist_eq_edistToSet_of_convClosure_eq hacyc hconv
      (hs₁ ▸ ENat.natCast_lt_top _)
    have hc_eq : cAll q₁.1 = cAll q₂.1 := huniq.unique ⟨hcAll_mem q₁.1, hs₁.trans hed₁.symm⟩
      ⟨hcAll_mem q₂.1, hs₂.trans hed₂.symm⟩
    exact hne_q (Prod.ext (hcAll_inj hc_eq) (Fin.ext hℓ_eq))
  have hpart_all : ∀ x : Fin 1 → M, ∃! j : pieceIdx, j ∈ pieceAll ∧
      (pieceForm j).Realize (Sum.elim x paramAll) := fun x ↦ by
    by_cases hout : (outerDistFormula m K).Realize (Sum.elim x a)
    · refine ⟨none, ⟨Finset.mem_insert_self _ _, (hliftA_real _ x).mpr hout⟩,
        fun j ⟨hj, hreal⟩ ↦ ?_⟩
      cases j with
      | none => rfl
      | some q =>
        exfalso
        rcases Finset.mem_insert.mp hj with hnone | hmem
        · cases hnone
        · obtain ⟨q', hq'_in, hqq'⟩ := Finset.mem_image.mp hmem
          have hq_eq : q' = q := Option.some.inj hqq'
          rw [hq_eq] at hq'_in
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hq'_in).2
          have hxs := (hsphAll_real q x).mp hreal
          have hyc : G.edist (x 0) (cAll q.1) = q.2.1 :=
            SimpleGraph.edist_comm.trans (G.mem_avoidBranchSphere_iff.mp hxs).1
          have hadd := edist_eq_add_of_pathSet_inter_eq_singleton hacyc hconv (hcAll_mem q.1)
            (hyc ▸ ENat.natCast_lt_top _) ((edist_and_pathSet_inter_iff_mem_avoidBranchSphere hacyc
              (hcAll_mem q.1) q.2.1).mpr hxs).2 (a i) (subset_convClosure G A ⟨i, rfl⟩)
          rw [hyc] at hadd
          have hleK : G.edist (x 0) (a i) ≤ K := by
            rw [hadd, add_comm]; exact hi
          exact absurd hleK (not_le_of_gt (((realize_outerDistFormula_iff G m K x a).mp hout) i))
    · rw [realize_outerDistFormula_iff] at hout
      push Not at hout
      obtain ⟨i₀, hi₀⟩ := hout
      have hlt_C : G.edistToSet (x 0) C < ⊤ := lt_of_le_of_lt
        ((G.edistToSet_le_of_mem (subset_convClosure G A ⟨i₀, rfl⟩)).trans hi₀)
        (ENat.natCast_lt_top K)
      obtain ⟨c₀, ⟨hc₀_C, hc₀_min⟩, _⟩ :=
        existsUnique_edist_eq_edistToSet_of_convClosure_eq hacyc hconv hlt_C
      obtain ⟨j₀, hj₀⟩ := hcAll_cov c₀ hc₀_C
      subst hj₀
      have hle_ℓ : G.edist (x 0) (cAll j₀) ≤ K := by
        rw [← hc₀_min]
        exact (G.edistToSet_le_of_mem (subset_convClosure G A ⟨i₀, rfl⟩)).trans hi₀
      have hne_top : G.edist (x 0) (cAll j₀) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top K) hle_ℓ
      let ℓ₀ := (G.edist (x 0) (cAll j₀)).toNat
      have hℓ₀_le : ℓ₀ ≤ K := ENat.toNat_le_of_le_natCast hle_ℓ
      let q₀ : Fin N_C × Fin (K + 1) := (j₀, ⟨ℓ₀, Nat.lt_succ_of_le hℓ₀_le⟩)
      have hed_x : G.edist (x 0) (cAll q₀.1) = q₀.2.1 := (ENat.natCast_toNat hne_top).symm
      have hinter_x := pathSet_inter_eq_singleton_of_edist_eq_edistToSet hacyc hc₀_C hc₀_min hlt_C
      have hmem_sph : x 0 ∈ G.avoidBranchSphere (cAll q₀.1) q₀.2.1 C :=
        (edist_and_pathSet_inter_iff_mem_avoidBranchSphere hacyc hc₀_C q₀.2.1).mp ⟨hed_x, hinter_x⟩
      have hadd := edist_eq_add_of_pathSet_inter_eq_singleton hacyc hconv hc₀_C
        (hed_x ▸ ENat.natCast_lt_top _) hinter_x (a i₀) (subset_convClosure G A ⟨i₀, rfl⟩)
      have hq₀_in : q₀ ∈ I_in := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₀, by
        rw [SimpleGraph.edist_comm, hed_x, SimpleGraph.edist_comm, add_comm] at hadd
        exact hadd ▸ hi₀⟩
      refine ⟨some q₀, ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq₀_in),
        (hsphAll_real q₀ x).mpr hmem_sph⟩, fun j ⟨_, hreal⟩ ↦ ?_⟩
      cases j with
      | none =>
        exfalso
        have ho := (hliftA_real _ x).mp hreal
        have h1 := ((realize_outerDistFormula_iff G m K x a).mp ho) i₀
        exact absurd hi₀ (not_le_of_gt h1)
      | some q₁ =>
        by_contra hne_q
        exact hdisj_sph q₁ q₀ (fun h ↦ hne_q (congrArg some h)) (x 0)
          ⟨(hsphAll_real q₁ x).mp hreal, hmem_sph⟩
  let matchSet : Finset pieceIdx := pieceAll.filter fun j ↦
    ∀ x : Fin 1 → M, (pieceForm j).Realize (Sum.elim x paramAll) →
      ψ.Realize (Sum.elim x a)
  have hmatch_iff : ∀ x : Fin 1 → M,
      φ.Realize (Sum.elim x a) ↔
        ∃ j ∈ matchSet, (pieceForm j).Realize (Sum.elim x paramAll) := fun x ↦ by
    rw [hiff_φψ x]
    obtain ⟨j₀, ⟨hj₀_all, hj₀_real⟩, _⟩ := hpart_all x
    refine ⟨fun hψx ↦ ⟨j₀, Finset.mem_filter.mpr ⟨hj₀_all, fun y hy ↦ ?_⟩, hj₀_real⟩,
      fun ⟨j, hj, hy⟩ ↦ (Finset.mem_filter.mp hj).2 x hy⟩
    cases j₀ with
    | none =>
      rcases houter_const with hpos | hneg
      · exact hpos y ((hliftA_real _ y).mp hy)
      · exact absurd hψx (hneg x ((hliftA_real _ x).mp hj₀_real))
    | some q =>
      rcases hsph_const q with hpos | hneg
      · exact hpos y ((hsphAll_real q y).mp hy)
      · exact absurd hψx (hneg x ((hsphAll_real q x).mp hj₀_real))
  have hmatch_ne : matchSet.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rw [Formula.realize_instParam] at hx
    obtain ⟨j, hj, _⟩ := (hmatch_iff x).mp hx
    exact ⟨j, hj⟩
  have hp_sum : p = ∑ j ∈ matchSet, piecePoly j := by
    refine evalNonstdPoly_injective hF ?_
    rw [← hp]
    have hsum_ev : evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (∑ j ∈ matchSet, piecePoly j) =
        ∑ j ∈ matchSet, evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (piecePoly j) := by
      induction matchSet using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih => rw [Finset.sum_insert hj, evalNonstdPoly_add, ih, Finset.sum_insert hj]
    rw [hsum_ev]
    have hcard_j (j : pieceIdx) :
        evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) (piecePoly j) =
          nonstdCardDist H U (pieceForm j) paramAll := (hpiece_poly_props j).2.2.1.symm
    simp_rw [hcard_j]
    rw [nonstdCardDist_congr_of_realize_iff hF (fun x ↦ (hliftA_real φ x).symm)]
    obtain ⟨p_rep, h_rep⟩ := exists_cast_rep_tuple_one U paramAll
    let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
    let bigLeft : distLang.Formula (Fin 1 ⊕ Fin (m + N_C)) :=
      liftA φ ⇔ Formula.iSup (fun j : ↥matchSet ↦ pieceForm j.1)
    let bigRight : distLang.Formula (Fin 1 ⊕ Fin (m + N_C)) :=
      Formula.iInf fun j₁ : ↥matchSet ↦ Formula.iInf fun j₂ : ↥matchSet ↦
        if j₁.1 ≠ j₂.1 then ∼(pieceForm j₁.1 ⊓ pieceForm j₂.1) else ⊤
    let bigForm : distLang.Formula (Fin (m + N_C)) :=
      Formula.iAlls (Fin 1) (Formula.relabel Sum.swap (bigLeft ⊓ bigRight))
    have hbig_M :
        @Formula.Realize distLang M (distStructure G) (Fin (m + N_C)) bigForm paramAll := by
      change (Formula.iAlls (Fin 1) (Formula.relabel Sum.swap (bigLeft ⊓ bigRight))).Realize
        paramAll
      rw [Formula.realize_iAlls]
      intro x
      rw [Formula.realize_relabel, Formula.realize_inf]
      have hsub : Sum.elim paramAll x ∘ Sum.swap = Sum.elim x paramAll := by
        ext (z | i) <;> rfl
      rw [hsub]
      refine ⟨?_, Formula.realize_iInf.mpr fun j₁ ↦ Formula.realize_iInf.mpr fun j₂ ↦ ?_⟩
      · simp only [bigLeft, Formula.realize_iff, Formula.realize_iSup]
        constructor
        · intro hx
          obtain ⟨j, hj, hy⟩ := (hmatch_iff x).mp ((hliftA_real φ x).mp hx)
          exact ⟨⟨j, hj⟩, hy⟩
        · rintro ⟨⟨j, hj⟩, hy⟩
          exact (hliftA_real φ x).mpr ((hmatch_iff x).mpr ⟨j, hj, hy⟩)
      · split_ifs with hne_j
        · rw [Formula.realize_not, Formula.realize_inf]
          rintro ⟨h1, h2⟩
          obtain ⟨j₀, _, huniq⟩ := hpart_all x
          exact hne_j ((huniq j₁.1 ⟨(Finset.mem_filter.mp j₁.2).1, h1⟩).trans
            (huniq j₂.1 ⟨(Finset.mem_filter.mp j₂.2).1, h2⟩).symm)
        · simp
    have hbig_U : @Formula.Realize distLang M
        (@Ultraproduct.structure ℕ V U distLang (fun k ↦ distStructure (H k)))
        (Fin (m + N_C)) bigForm (fun t ↦ (p_rep t : M)) := by
      rw [← hF.model_T_infty_dist.1, ← h_rep]; exact hbig_M
    have hev_big := (Ultraproduct.realize_formula_cast (M := V) (u := U) bigForm p_rep).mp hbig_U
    rw [h_rep, nonstdCardDist_cast]
    have hsum_cast : (∑ j ∈ matchSet, nonstdCardDist H U (pieceForm j) (fun t ↦ (p_rep t : M))) =
        toFilterGerm (U : Filter ℕ) (fun k ↦ ∑ j ∈ matchSet,
          (fiberCard (M := V k) (pieceForm j) (fun t ↦ p_rep t k) : ℤ)) := by
      simp_rw [nonstdCardDist_cast, toFilterGerm_def]
      clear hp hbig_M hbig_U hev_big hpart_all hmatch_iff
      induction matchSet using Finset.induction_on with
      | empty => simp; rfl
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, ih, ← Filter.Germ.coe_add]
        congr 1; funext k; simp [Finset.sum_insert hj]
    rw [hsum_cast, toFilterGerm_eq_iff]
    refine hev_big.mono fun k hk ↦ ?_
    change (Formula.iAlls (Fin 1) (Formula.relabel Sum.swap (bigLeft ⊓ bigRight))).Realize
      (fun t ↦ p_rep t k) at hk
    rw [Formula.realize_iAlls] at hk
    have hswap_k : ∀ x : Fin 1 → V k,
        Sum.elim (fun t ↦ p_rep t k) x ∘ Sum.swap = Sum.elim x (fun t ↦ p_rep t k) := fun x ↦ by
      ext (z | i) <;> rfl
    have hk_eq : (Finset.univ.filter fun x : Fin 1 → V k ↦
        (liftA φ).Realize (Sum.elim x (fun t ↦ p_rep t k))) =
        matchSet.biUnion fun j ↦ Finset.univ.filter fun x : Fin 1 → V k ↦
          (pieceForm j).Realize (Sum.elim x (fun t ↦ p_rep t k)) := by
      ext x
      have hkx := hk x
      rw [Formula.realize_relabel, Formula.realize_inf, hswap_k x] at hkx
      simp only [bigLeft, Formula.realize_iff, Formula.realize_iSup] at hkx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hx
        obtain ⟨⟨j, hj⟩, hy⟩ := hkx.1.mp hx
        exact ⟨j, hj, hy⟩
      · rintro ⟨j, hj, hy⟩
        exact hkx.1.mpr ⟨⟨j, hj⟩, hy⟩
    have hk_disj : (matchSet : Set pieceIdx).PairwiseDisjoint fun j ↦
        Finset.univ.filter fun x : Fin 1 → V k ↦
          (pieceForm j).Realize (Sum.elim x (fun t ↦ p_rep t k)) := by
      intro j₁ hj₁ j₂ hj₂ hne_j
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hkx := hk x
      rw [Formula.realize_relabel, Formula.realize_inf, hswap_k x] at hkx
      have hnot := Formula.realize_iInf.mp (Formula.realize_iInf.mp hkx.2 ⟨j₁, hj₁⟩) ⟨j₂, hj₂⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hne_j h, Formula.realize_not, Formula.realize_inf]
        at hnot
      exact hnot ⟨hx₁, hx₂⟩
    have hcard_k : fiberCard (M := V k) (liftA φ) (fun t ↦ p_rep t k) =
        ∑ j ∈ matchSet, fiberCard (M := V k) (pieceForm j) (fun t ↦ p_rep t k) := by
      have hf_eq : ∀ ψ₀ : distLang.Formula (Fin 1 ⊕ Fin (m + N_C)),
          fiberCard (M := V k) ψ₀ (fun t ↦ p_rep t k) =
            (Finset.univ.filter fun x : Fin 1 → V k ↦
              ψ₀.Realize (Sum.elim x (fun t ↦ p_rep t k))).card := fun ψ₀ ↦ by
        let S_k : Finset (Fin 1 → V k) :=
          Finset.univ.filter fun x : Fin 1 → V k ↦ ψ₀.Realize (Sum.elim x (fun t ↦ p_rep t k))
        rw [fiberCard_def, Nat.card_eq_fintype_card,
          Fintype.card_of_subtype S_k (fun _ ↦ by simp [S_k])]
      rw [hf_eq, hk_eq, Finset.card_biUnion hk_disj]
      exact Finset.sum_congr rfl fun j _ ↦ (hf_eq _).symm
    dsimp only
    exact_mod_cast hcard_k
  obtain ⟨hlc_sum, hdeg_sum⟩ := leadingPairDeg_sum_of_leadingCoeffLex_pos matchSet hmatch_ne
    piecePoly fun j _ ↦ (hpiece_poly_props j).1
  rw [← hp_sum] at hlc_sum hdeg_sum
  have hord_eq : pairDegToOrdinal (leadingPairDeg p) =
      matchSet.sup' hmatch_ne pieceRk := by
    rw [show leadingPairDeg p = ofLex (toLex (leadingPairDeg p)) from rfl, hdeg_sum,
      ← pairDegToOrdinal_sup' matchSet hmatch_ne (fun j ↦ leadingPairDeg (piecePoly j))]
    exact Finset.sup'_congr hmatch_ne rfl fun j _ ↦ (hpiece_poly_props j).2.1
  have hrk_iSup := hasOrdMorleyRankIn_iSup_finset matchSet hmatch_ne
    (fun j ↦ (pieceForm j).instParam paramAll) pieceRk
    fun j _ ↦ (hpiece_poly_props j).2.2.2
  have hcongr_top : ∀ x : Fin 1 → M,
      (φ.instParam a).Realize x ↔
        (Formula.iSup fun j : ↥matchSet ↦ (pieceForm j.1).instParam paramAll).Realize x :=
    fun x ↦ by
      simp only [Formula.realize_instParam, Formula.realize_iSup]
      rw [hmatch_iff x]
      exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩, fun ⟨⟨j, hj⟩, hx⟩ ↦ ⟨j, hj, hx⟩⟩
  refine ⟨hlc_sum, ?_⟩
  rw [hord_eq, Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
    ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff]
  rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
    ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff] at hrk_iSup
  exact ⟨(Formula.OrdMorleyRankGeIn.congr hcongr_top).mpr hrk_iSup.1,
    fun h ↦ hrk_iSup.2 ((Formula.OrdMorleyRankGeIn.congr hcongr_top).mp h)⟩

/-- **Theorem 6.2, case $k = 1$ (`Language.graph`)**: in any forest ultraproduct
`IsForestUltraproduct H d U`, every nonempty $1$-variable `Language.graph`-definable set `φ(x; a)`
with counting polynomial `p` satisfies `0 < leadingCoeffLex p` and
`HasOrdMorleyRankIn M ((ω * m) ⊕ n)`, where `(m, n) = leadingPairDeg p`. -/
theorem hasOrdMorleyRankIn_oneVar_of_isForestUltraproduct_graph {V : ℕ → Type*}
    [∀ k, Fintype (V k)] {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d : ℕ → ℕ} {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {m : ℕ}
    (φ : Language.graph.Formula (Fin 1 ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardGraph H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin 1 → (U : Filter ℕ).Product V,
      (let _ : Language.graph.Structure ((U : Filter ℕ).Product V) :=
        (ultraproductGraph H U).structure
      (φ.instParam a).Realize x)) :
    0 < leadingCoeffLex p ∧
      (let _ : Language.graph.Structure ((U : Filter ℕ).Product V) :=
        (ultraproductGraph H U).structure
      (φ.instParam a).HasOrdMorleyRankIn ((U : Filter ℕ).Product V)
        (pairDegToOrdinal (leadingPairDeg p))) := by
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : Language.graph.Structure M := G.structure
  let _ : distLang.Structure M := distStructure G
  let φd : distLang.Formula (Fin 1 ⊕ Fin m) := graphToDistLHom.onFormula φ
  have hrel : ∀ x : Fin 1 → M,
      (φ.instParam a).Realize x ↔ (φd.instParam a).Realize x := fun x ↦ by
    rw [Formula.realize_instParam, Formula.realize_instParam]
    exact (realize_onFormula_graphToDistLHom G φ _).symm
  have hp_d : nonstdCardDist H U φd a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p := by
    rw [← hp]
    exact (nonstdCardGraph_eq_nonstdCardDist_of_realize_iff hF fun x ↦
      (realize_onFormula_graphToDistLHom G φ _).symm).symm
  have hne_d : ∃ x : Fin 1 → M, (φd.instParam a).Realize x :=
    let ⟨x, hx⟩ := hne; ⟨x, (hrel x).mp hx⟩
  obtain ⟨hlc, hrk_d⟩ :=
    hasOrdMorleyRankIn_oneVar_of_isForestUltraproduct_dist hF φd a hp_d hne_d
  exact ⟨hlc, (hasOrdMorleyRankIn_graph_iff_dist G rfl rfl hrel
    (pairDegToOrdinal (leadingPairDeg p))).mpr hrk_d⟩

private noncomputable def instParamOnSet {L : Language.{uL, vL}} {M : Type wL} {α β : Type*}
    (φ : L.Formula (α ⊕ β)) {A : Set M} (a : β → M) (ha : Set.range a ⊆ A) :
    L[[A]].Formula α :=
  ((L.lhomWithConstants A).onFormula φ).subst
    (Sum.elim Term.var fun j ↦ (L.con ⟨a j, ha ⟨j, rfl⟩⟩).term)

private lemma realize_instParamOnSet {L : Language.{uL, vL}} {M : Type wL} [L.Structure M]
    {α β : Type*} (φ : L.Formula (α ⊕ β)) {A : Set M} (a : β → M) (ha : Set.range a ⊆ A)
    (x : α → M) :
    (instParamOnSet φ a ha).Realize x ↔ (φ.instParam a).Realize x := by
  rw [instParamOnSet, Formula.Realize, BoundedFormula.realize_subst,
    Formula.realize_instParam, ← Formula.Realize, LHom.realize_onFormula]
  exact Eq.to_iff <| congrArg φ.Realize (by ext (u | v) <;> simp)

/-- **Generic realization for $1$-variable definable sets (`distLang`)**: in any forest
ultraproduct `M`, every nonempty $1$-variable `distLang`-definable set `φ(x; a)` over any finite
parameter superset `A ⊇ range a` contains a generic element `b : Fin 1 → M` satisfying
`SU(b / A) = RM(b / A) = RM(φ(x; a)) = (ω * m) ⊕ n`. -/
theorem exists_generic_oneVar_of_isForestUltraproduct_dist {V : ℕ → Type*}
    [∀ k, Fintype (V k)] {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d : ℕ → ℕ} {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {m : ℕ}
    (φ : distLang.Formula (Fin 1 ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {A : Set ((U : Filter ℕ).Product V)} (hA : A.Finite) (hA_sub : Set.range a ⊆ A)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardDist H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin 1 → (U : Filter ℕ).Product V,
      (let _ : distLang.Structure ((U : Filter ℕ).Product V) :=
        distStructure (ultraproductGraph H U)
      (φ.instParam a).Realize x)) :
    let M := (U : Filter ℕ).Product V
    let _ : distLang.Structure M := distStructure (ultraproductGraph H U)
    let _ : Nonempty M := (hF.infinite).nonempty
    0 < leadingCoeffLex p ∧
      ∃ b : Fin 1 → M, (φ.instParam a).Realize b ∧
        HasSURank M ((distLang[[A]].completeTheory M).typeOf b)
          (pairDegToOrdinal (leadingPairDeg p)) ∧
        HasTypeOrdMorleyRank M A ((distLang[[A]].completeTheory M).typeOf b)
          (pairDegToOrdinal (leadingPairDeg p)) := by
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : distLang.Structure M := distStructure G
  let _ : Nonempty M := (hF.infinite).nonempty
  obtain ⟨hlc, hrk⟩ :=
    hasOrdMorleyRankIn_oneVar_of_isForestUltraproduct_dist hF φ a hp hne
  have hSat := isTypeSaturated_dist_of_isForestUltraproduct hF
  have hA_card : #A < ℵ₁ := by
    have : Finite ↥A := hA.to_subtype
    exact (Cardinal.lt_aleph0_of_finite ↥A).trans (by simp)
  let φA : distLang[[A]].Formula (Fin 1) := instParamOnSet φ a hA_sub
  have hcongr : ∀ x : Fin 1 → M, (φ.instParam a).Realize x ↔ φA.toAmbient.Realize x := fun x ↦ by
    rw [Formula.realize_toAmbient, realize_instParamOnSet]
  have hrk_A : φA.toAmbient.HasOrdMorleyRankIn M (pairDegToOrdinal (leadingPairDeg p)) := by
    rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
      ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff] at hrk ⊢
    exact ⟨(Formula.OrdMorleyRankGeIn.congr hcongr).mp hrk.1,
      fun h ↦ hrk.2 ((Formula.OrdMorleyRankGeIn.congr hcongr).mpr h)⟩
  rw [hasOrdMorleyRankIn_iff_exists_max_type hSat Cardinal.aleph0_lt_aleph_one.le hA_card] at hrk_A
  obtain ⟨b, hb_real, hb_rm⟩ := hrk_A.1
  have hbm : b = ![b 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  have hboth := hasSURank_and_hasTypeOrdMorleyRank_oneVar_T_infty_dist G rfl
    hF.model_T_infty_dist.2 hSat Cardinal.aleph0_lt_aleph_one.le hA (b 0)
  rw [← hbm] at hboth
  have hord_eq : ordinalDist G (b 0) A = pairDegToOrdinal (leadingPairDeg p) :=
    le_antisymm
      (not_lt.mp fun hlt ↦ (hasTypeOrdMorleyRank_iff.mp hb_rm).2
        ((hasTypeOrdMorleyRank_iff.mp hboth.2).1.anti_left (Order.add_one_le_of_lt hlt)))
      (not_lt.mp fun hlt ↦ (hasTypeOrdMorleyRank_iff.mp hboth.2).2
        ((hasTypeOrdMorleyRank_iff.mp hb_rm).1.anti_left (Order.add_one_le_of_lt hlt)))
  rw [hord_eq] at hboth
  exact ⟨hlc, b, (realize_instParamOnSet φ a hA_sub b).mp hb_real, hboth.1, hb_rm⟩

/-- **Generic realization for $1$-variable definable sets (`Language.graph`)**: in any forest
ultraproduct `M`, every nonempty $1$-variable `Language.graph`-definable set `φ(x; a)` over any
finite parameter superset `A ⊇ range a` contains a generic element `b : Fin 1 → M` satisfying
`SU(b / A) = RM(b / A) = RM(φ(x; a)) = (ω * m) ⊕ n`. -/
theorem exists_generic_oneVar_of_isForestUltraproduct_graph {V : ℕ → Type*}
    [∀ k, Fintype (V k)] {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d : ℕ → ℕ} {U : Ultrafilter ℕ} (hF : IsForestUltraproduct H d U) {m : ℕ}
    (φ : Language.graph.Formula (Fin 1 ⊕ Fin m)) (a : Fin m → (U : Filter ℕ).Product V)
    {A : Set ((U : Filter ℕ).Product V)} (hA : A.Finite) (hA_sub : Set.range a ⊆ A)
    {p : MvPolynomial (Fin 2) ℤ}
    (hp : nonstdCardGraph H U φ a = evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p)
    (hne : ∃ x : Fin 1 → (U : Filter ℕ).Product V,
      (let _ : Language.graph.Structure ((U : Filter ℕ).Product V) :=
        (ultraproductGraph H U).structure
      (φ.instParam a).Realize x)) :
    let M := (U : Filter ℕ).Product V
    let _ : Language.graph.Structure M := (ultraproductGraph H U).structure
    let _ : Nonempty M := (hF.infinite).nonempty
    0 < leadingCoeffLex p ∧
      ∃ b : Fin 1 → M, (φ.instParam a).Realize b ∧
        HasSURank M ((Language.graph[[A]].completeTheory M).typeOf b)
          (pairDegToOrdinal (leadingPairDeg p)) ∧
        HasTypeOrdMorleyRank M A ((Language.graph[[A]].completeTheory M).typeOf b)
          (pairDegToOrdinal (leadingPairDeg p)) := by
  let M := (U : Filter ℕ).Product V
  let G := ultraproductGraph H U
  let _ : Language.graph.Structure M := G.structure
  let _ : distLang.Structure M := distStructure G
  let _ : Nonempty M := (hF.infinite).nonempty
  obtain ⟨hlc, hrk⟩ :=
    hasOrdMorleyRankIn_oneVar_of_isForestUltraproduct_graph hF φ a hp hne
  have hSat_d := isTypeSaturated_dist_of_isForestUltraproduct hF
  have hSat_g : Language.graph.IsTypeSaturated M ℵ₁ :=
    (isTypeSaturated_graph_iff_distLang G rfl rfl ℵ₁).mpr hSat_d
  have hA_card : #A < ℵ₁ := by
    have : Finite ↥A := hA.to_subtype
    exact (Cardinal.lt_aleph0_of_finite ↥A).trans (by simp)
  let φA : Language.graph[[A]].Formula (Fin 1) := instParamOnSet φ a hA_sub
  have hcongr : ∀ x : Fin 1 → M, (φ.instParam a).Realize x ↔ φA.toAmbient.Realize x := fun x ↦ by
    rw [Formula.realize_toAmbient, realize_instParamOnSet]
  have hrk_A : φA.toAmbient.HasOrdMorleyRankIn M (pairDegToOrdinal (leadingPairDeg p)) := by
    rw [Formula.hasOrdMorleyRankIn_iff, BooleanAlgebra.hasOrdMorleyRank_iff,
      ← Formula.ordMorleyRankGeIn_iff, ← Formula.ordMorleyRankGeIn_iff] at hrk ⊢
    exact ⟨(Formula.OrdMorleyRankGeIn.congr hcongr).mp hrk.1,
      fun h ↦ hrk.2 ((Formula.OrdMorleyRankGeIn.congr hcongr).mpr h)⟩
  rw [hasOrdMorleyRankIn_iff_exists_max_type hSat_g
    Cardinal.aleph0_lt_aleph_one.le hA_card] at hrk_A
  obtain ⟨b, hb_real, hb_rm⟩ := hrk_A.1
  have hbm : b = ![b 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  have hboth := hasSURank_and_hasTypeOrdMorleyRank_oneVar_T_infty G rfl
    hF.model_T_infty hSat_g Cardinal.aleph0_lt_aleph_one.le hA (b 0)
  rw [← hbm] at hboth
  have hord_eq : ordinalDist G (b 0) A = pairDegToOrdinal (leadingPairDeg p) :=
    le_antisymm
      (not_lt.mp fun hlt ↦ (hasTypeOrdMorleyRank_iff.mp hb_rm).2
        ((hasTypeOrdMorleyRank_iff.mp hboth.2).1.anti_left (Order.add_one_le_of_lt hlt)))
      (not_lt.mp fun hlt ↦ (hasTypeOrdMorleyRank_iff.mp hboth.2).2
        ((hasTypeOrdMorleyRank_iff.mp hb_rm).1.anti_left (Order.add_one_le_of_lt hlt)))
  rw [hord_eq] at hboth
  exact ⟨hlc, b, (realize_instParamOnSet φ a hA_sub b).mp hb_real, hboth.1, hb_rm⟩

end Papers.arxiv_2309_00991
