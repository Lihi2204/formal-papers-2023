module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Farrokhi Derakhshandeh Ghouchan,
   Ali Akbar Yazdan Pour, "Gr\"obner basis and Krull dimension of Lov\'asz-Saks-Sherijver ideal
   associated to a tree", arXiv:2305.18587, https://arxiv.org/abs/2305.18587. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.MinimalBasis
public import Papers.arxiv_2305_18587.GroebnerBasis
public import Papers.arxiv_2305_18587.InitialComplex

import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced
import TauCeti.RingTheory.MvPolynomial.MonomialOrder

/-!
# Ascending-Labeling Gröbner Basis and Star/Path Examples (Corollary 2.2)

Formalization of Corollary 2.2 (`main.tex:397–412`) and the Section 2 reduced Gröbner basis
examples for the star graph `S_n` and path graph `P_n` (`main.tex:414–424`), all proved under
standard Lean axioms.

## Main declarations

- `groebnerBasis_ascendingTreeGroebnerSet`, `groebnerBasis_ascendingTreeGroebnerSet_of_labeling`:
  Corollary 2.2, showing `ascendingTreeGroebnerSet T K` is a Gröbner basis of `lssTwoIdeal T K`.
- `initialIdeal_lssTwoIdeal_eq_ascendingInitialIdeal`: equality of `(lssOrder (Fin n)).initialIdeal
  (lssTwoIdeal T K)` and `ascendingInitialIdeal T K`.
- `starZeroGroebnerSet`, `ascendingTreeGroebnerSet_starGraph_zero`,
  `isReducedGroebnerBasis_starGraph_zero`: reduced Gröbner basis of `S_n` with center `0`
  (repaired from literal `2` in `main.tex:417–419`).
- `pathGroebnerSet`, `isReducedGroebnerBasis_pathGraph`: reduced Gröbner basis of `P_n`
  (`main.tex:420–423`).
-/

public section

namespace Papers.arxiv_2305_18587

open scoped MonomialOrder

/-! ### 1. Corollary 2.2: Gröbner Basis for Ascending Labelings -/

section Corollary22

private lemma sum_single_apply_eq {V : Type*} [DecidableEq V] {f : V → V ⊕ V}
    (hf : Function.Injective f) (s : Finset V) (a : V) :
    (∑ w ∈ s, Finsupp.single (f w) 1) (f a) = if a ∈ s then 1 else 0 := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx, Finsupp.add_apply, ih, Finsupp.single_apply, hf.eq_iff]
    by_cases hxa : a = x
    · subst hxa; simp [hx]
    · simp [hxa, Ne.symm hxa]

private lemma monomial_add_single_mul {V K : Type*} [CommSemiring K] (M₀ : V ⊕ V →₀ ℕ)
    (a : V ⊕ V) (p : MvPolynomial (V ⊕ V) K) :
    MvPolynomial.monomial (M₀ + Finsupp.single a 1) (1 : K) * p =
      MvPolynomial.monomial M₀ 1 * (MvPolynomial.X a * p) := by
  rw [MvPolynomial.X, ← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul]

private lemma tsub_add_add_cancel {σ : Type*} {L A M : σ →₀ ℕ} (h : A + M ≤ L) :
    L - (A + M) + M = L - A := by
  ext z; have := h z; simp only [Finsupp.tsub_apply, Finsupp.add_apply] at this ⊢; omega

private lemma tsub_quad {σ : Type*} (L : σ →₀ ℕ) (a b c d : σ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : 1 ≤ L a) (hb : 1 ≤ L b) (hc : 1 ≤ L c) (hd : 1 ≤ L d) :
    let D := Finsupp.single a 1 + Finsupp.single b 1 +
      (Finsupp.single c 1 + Finsupp.single d 1)
    L - (Finsupp.single a 1 + Finsupp.single b 1) =
      (L - D) + Finsupp.single c 1 + Finsupp.single d 1 ∧
    L - (Finsupp.single c 1 + Finsupp.single d 1) =
      (L - D) + Finsupp.single a 1 + Finsupp.single b 1 := by
  classical
  constructor <;> ext z <;> simp only [Finsupp.tsub_apply, Finsupp.add_apply,
    Finsupp.single_apply] <;> split_ifs <;> simp_all

private lemma sPoly_even_even_empty_eq {V : Type*} {T : SimpleGraph V} {K : Type*} [CommRing K]
    [Nontrivial K] [LinearOrder V] [WellFoundedGT V] {u₁ u₂ v₁ v₂ : V} (hu : u₁ < u₂)
    (hv : v₁ < v₂) (P : T.Walk u₁ u₂) (Q : T.Walk v₁ v₂) :
    let L := (lssOrder V).degree (gEvenPath T K P ∅) ⊔ (lssOrder V).degree (gEvenPath T K Q ∅)
    (lssOrder V).sPolynomial (gEvenPath T K P ∅) (gEvenPath T K Q ∅) =
      MvPolynomial.monomial (L - (Finsupp.single (Sum.inl v₁) 1 + Finsupp.single (Sum.inr v₂) 1))
        1 * (xVar v₂ * yVar v₁) -
      MvPolynomial.monomial (L - (Finsupp.single (Sum.inl u₁) 1 + Finsupp.single (Sum.inr u₂) 1))
        1 * (xVar u₂ * yVar u₁) := by
  intro L
  have term {a b : V} (hab : a < b) (W : T.Walk a b)
      (hL : (lssOrder V).degree (gEvenPath T K W ∅) ≤ L) :
      let M : V ⊕ V →₀ ℕ := ∑ w ∈ interiorVertices W, Finsupp.single (Sum.inr w) 1
      gEvenPath T K W ∅ = MvPolynomial.monomial ((lssOrder V).degree (gEvenPath T K W ∅)) 1 +
        -(MvPolynomial.monomial M (1 : K) * (xVar b * yVar a)) ∧
      MvPolynomial.monomial (L - (lssOrder V).degree (gEvenPath T K W ∅)) (1 : K) *
        -(MvPolynomial.monomial M (1 : K) * (xVar b * yVar a)) =
        -(MvPolynomial.monomial
          (L - (Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inr b) 1)) (1 : K) *
          (xVar b * yVar a)) := by
    intro M; constructor
    · rw [degree_gEvenPath T K hab, gEvenPath_eq_monomial_mul, mul_sub,
        show (xVar a * yVar b : MvPolynomial (V ⊕ V) K) = MvPolynomial.monomial
          (Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inr b) 1) 1 by
          simp [xVar_apply, yVar_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial],
        MvPolynomial.monomial_mul_monomial, one_mul, ← sub_eq_add_neg]
      simp only [Finset.sum_empty, Finset.sdiff_empty, zero_add, add_zero]; rw [add_comm M]
    · rw [mul_neg, ← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul,
        degree_gEvenPath T K hab]
      rw [degree_gEvenPath T K hab] at hL
      simp only [Finset.sum_empty, Finset.sdiff_empty, add_zero] at hL ⊢
      rw [tsub_add_add_cancel hL]
  have h1 := term hu P le_sup_left; have h2 := term hv Q le_sup_right
  have hm (g t : MvPolynomial (V ⊕ V) K) (hA : (lssOrder V).degree g ≤ L)
      (hg : g = MvPolynomial.monomial ((lssOrder V).degree g) 1 + t) :
      MvPolynomial.monomial (L - (lssOrder V).degree g) 1 * g =
        MvPolynomial.monomial L 1 + MvPolynomial.monomial (L - (lssOrder V).degree g) 1 * t := by
    conv_lhs => rhs; rw [hg]
    rw [mul_add, MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le hA]
  rw [MonomialOrder.sPolynomial_def, leadingCoeff_gEvenPath T K hu P ∅,
    leadingCoeff_gEvenPath T K hv Q ∅, hm _ _ le_sup_left h1.1, hm _ _ le_sup_right h2.1,
    add_sub_add_left_eq_sub, h1.2, h2.2, neg_sub_neg]

private lemma mem_supp_of_deg_even_empty {V : Type*} {T : SimpleGraph V} {K : Type*} [CommRing K]
    [Nontrivial K] [LinearOrder V] [WellFoundedGT V] {u v : V} (huv : u < v) {P : T.Walk u v}
    (z : V ⊕ V) (hz : z ∈ ((lssOrder V).degree (gEvenPath T K P ∅)).support) :
    Sum.elim id id z ∈ P.support := by
  rw [Finsupp.mem_support_iff, degree_gEvenPath T K huv] at hz
  rcases z with w | w <;> by_contra hnw <;> apply hz
  · simp [show u ≠ w from fun h ↦ hnw (h ▸ P.start_mem_support)]
  · simp [Finsupp.single_apply, Finset.sum_ite_eq',
      show v ≠ w from fun h ↦ hnw (h ▸ P.end_mem_support),
      show w ∉ interiorVertices P from fun h ↦ hnw (mem_interiorVertices.mp h).1]

private lemma one_le_sup_even_even_y {V : Type*} {T : SimpleGraph V} (K : Type*) [CommRing K]
    [Nontrivial K] [LinearOrder V] [WellFoundedGT V] {u₁ u₂ v₁ v₂ w : V} (hu : u₁ < u₂)
    (hv : v₁ < v₂) {P : T.Walk u₁ u₂} {Q : T.Walk v₁ v₂}
    (hw : (w ∈ P.support ∧ w ≠ u₁) ∨ (w ∈ Q.support ∧ w ≠ v₁)) :
    1 ≤ ((lssOrder V).degree (gEvenPath T K P ∅) ⊔
      (lssOrder V).degree (gEvenPath T K Q ∅)) (Sum.inr w) := by
  have single_le {a b : V} (hab : a < b) {W : T.Walk a b} (hmem : w ∈ W.support) (hne : w ≠ a) :
      1 ≤ (lssOrder V).degree (gEvenPath T K W ∅) (Sum.inr w) := by
    rw [degree_gEvenPath T K hab]; by_cases hwb : w = b
    · subst hwb; simp
    · simp only [Finset.sum_empty, add_zero, Finset.sdiff_empty, Finsupp.add_apply,
        Finsupp.single_apply, reduceCtorEq, ↓reduceIte, sum_single_apply_eq Sum.inr_injective]
      simp [mem_interiorVertices.mpr ⟨hmem, hne, hwb⟩]
  rw [Finsupp.sup_apply]
  exact hw.elim (fun ⟨h, hne⟩ ↦ le_trans (single_le hu h hne) le_sup_left)
    (fun ⟨h, hne⟩ ↦ le_trans (single_le hv h hne) le_sup_right)

private lemma not_mem_dropUntil_start {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v z : V}
    {Q : G.Walk u v} (hQ : Q.IsPath) (hz : z ∈ Q.support) (hzu : z ≠ u) :
    u ∉ (Q.dropUntil z hz).support := by
  intro hu; have hspec := congrArg SimpleGraph.Walk.support (Q.take_spec hz)
  rw [SimpleGraph.Walk.support_append] at hspec
  have hnd := (List.nodup_append.mp (hspec ▸ hQ.support_nodup)).2.2 u
    (Q.takeUntil z hz).start_mem_support u
  cases hd : Q.dropUntil z hz with
  | nil => rw [hd, SimpleGraph.Walk.support_nil] at hu; exact hzu (List.mem_singleton.mp hu).symm
  | cons _ R =>
    rw [hd, SimpleGraph.Walk.support_cons] at hu
    rw [hd, SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
    exact hnd ((List.mem_cons.mp hu).resolve_left hzu.symm) rfl

private lemma sPoly_even_even_ascending {V : Type*} {n : ℕ} {T : SimpleGraph V} {K : Type*}
    [Field K] [LinearOrder V] [WellFoundedGT V] {ℓ : V ≃ Fin n} (hℓ : IsAscendingLabeling T ℓ)
    (hord : ∀ a b : V, a < b ↔ ℓ a < ℓ b) {G : Set (MvPolynomial (V ⊕ V) K)}
    (hG_odd : ∀ {a b : V} (R : T.Walk a b), R.IsPath → a < b → Odd R.length → gOddPath T K R ∈ G)
    (hG_even : ∀ {a b : V} (R : T.Walk a b), R.IsPath → a < b → Even R.length →
      gEvenPath T K R ∅ ∈ G)
    {u₁ u₂ v₁ v₂ : V} {P : T.Walk u₁ u₂} {Q : T.Walk v₁ v₂} (hP : P.IsPath) (hQ : Q.IsPath)
    (hu : u₁ < u₂) (hv : v₁ < v₂) (huv : u₁ ≤ v₁) (hPev : Even P.length) (hQev : Even Q.length)
    (hnd : ¬ Disjoint ((lssOrder V).degree (gEvenPath T K P ∅)).support
      ((lssOrder V).degree (gEvenPath T K Q ∅)).support) :
    (lssOrder V).IsRemainder
      ((lssOrder V).sPolynomial (gEvenPath T K P ∅) (gEvenPath T K Q ∅)) G 0 := by
  have hT := hℓ.isTree
  by_cases h11 : u₁ = v₁
  · subst h11
    refine sPoly_even_even_shared hT hG_odd hG_even (Or.inr ⟨rfl, rfl, fun R hR hmem ↦ ?_⟩)
      hP hQ hu hv le_rfl hPev hQev (isOddSubset_empty P) (isOddSubset_empty Q) hnd
      fun hlt ↦ absurd hlt (lt_irrefl _)
    cases R with
    | nil => simp [interiorVertices_def] at hmem
    | cons _ q => exact absurd q.end_mem_support (List.nodup_cons.mp hR.support_nodup).1
  · have hu1v1 : u₁ < v₁ := lt_of_le_of_ne huv h11
    by_cases h22 : u₂ = v₂
    · subst h22
      refine sPoly_even_even_shared hT hG_odd hG_even (Or.inr ⟨rfl, rfl, fun R hR hmem ↦ ?_⟩)
        hP hQ hu hv huv hPev hQev (isOddSubset_empty P) (isOddSubset_empty Q) hnd
        fun _ hne22 ↦ absurd rfl hne22
      have hlt := hℓ.lt_max_endpoints_of_mem_interiorVertices hR hmem
      rw [max_eq_right ((hord _ _).mp hu1v1).le] at hlt
      exact absurd (hlt.trans ((hord _ _).mp hv)) (lt_irrefl _)
    · let L := (lssOrder V).degree (gEvenPath T K P ∅) ⊔ (lssOrder V).degree (gEvenPath T K Q ∅)
      obtain ⟨hL1, hL2⟩ := tsub_quad L (Sum.inl u₁) (Sum.inr u₂) (Sum.inl v₁) (Sum.inr v₂)
        (by simp) (by simp [h11]) (by simp) (by simp) (by simp [h22]) (by simp)
        ((le_sup_left : _ ≤ L) (Sum.inl u₁) |>.trans' (by rw [degree_gEvenPath T K hu]; simp))
        ((le_sup_left : _ ≤ L) (Sum.inr u₂) |>.trans' (by rw [degree_gEvenPath T K hu]; simp))
        ((le_sup_right : _ ≤ L) (Sum.inl v₁) |>.trans' (by rw [degree_gEvenPath T K hv]; simp))
        ((le_sup_right : _ ≤ L) (Sum.inr v₂) |>.trans' (by rw [degree_gEvenPath T K hv]; simp))
      let G₀ : V ⊕ V →₀ ℕ := L - (Finsupp.single (Sum.inl u₁) 1 + Finsupp.single (Sum.inr u₂) 1 +
        (Finsupp.single (Sum.inl v₁) 1 + Finsupp.single (Sum.inr v₂) 1))
      have hG₀_inr {w : V} (hL : 1 ≤ L (Sum.inr w)) (hwu2 : w ≠ u₂) (hwv2 : w ≠ v₂)
          {M₁ M₂ : V ⊕ V →₀ ℕ} : 1 ≤ (G₀ + M₁ + M₂) (Sum.inr w) := by
        dsimp only [G₀]; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
          reduceCtorEq, ↓reduceIte, Sum.inr.injEq, hwu2.symm, hwv2.symm]; omega
      rw [Finset.not_disjoint_iff] at hnd; obtain ⟨z₀, hzP₀, hzQ₀⟩ := hnd
      let z := Sum.elim id id z₀
      have hzP : z ∈ P.support := mem_supp_of_deg_even_empty hu z₀ hzP₀
      have hzQ : z ∈ Q.support := mem_supp_of_deg_even_empty hv z₀ hzQ₀
      by_cases hcol : hT.coloringTwo u₁ = hT.coloringTwo v₁
      · let f₁ : MvPolynomial (V ⊕ V) K :=
          MvPolynomial.monomial (G₀ + Finsupp.single (Sum.inl v₂) 1 +
            Finsupp.single (Sum.inr u₂) 1) 1 * (xVar u₁ * yVar v₁ - xVar v₁ * yVar u₁)
        let f₂ : MvPolynomial (V ⊕ V) K :=
          MvPolynomial.monomial (G₀ + Finsupp.single (Sum.inl v₁) 1 +
            Finsupp.single (Sum.inr u₁) 1) 1 * (xVar v₂ * yVar u₂ - xVar u₂ * yVar v₂)
        have hne2 : (xVar v₂ * yVar u₂ - xVar u₂ * yVar v₂ : MvPolynomial (V ⊕ V) K) ≠ 0 :=
          skewTwoGen_ne_zero_of_ne K (Ne.symm h22)
        have hdeg_ne : (lssOrder V).degree f₁ ≠ (lssOrder V).degree f₂ := by
          intro heq; have hu1 := congrArg (fun d : V ⊕ V →₀ ℕ ↦ d (Sum.inl u₁)) heq
          dsimp only [f₁, f₂] at hu1
          rw [lssOrder_degree_monomial_mul_of_ne_zero _ (skewTwoGen_ne_zero K hu1v1),
            lssOrder_degree_monomial_mul_of_ne_zero _ hne2, degree_skewTwoGen K hu1v1] at hu1
          have hd2 : (lssOrder V).degree (xVar v₂ * yVar u₂ - xVar u₂ * yVar v₂ :
              MvPolynomial (V ⊕ V) K) (Sum.inl u₁) = 0 := by
            rcases lt_or_gt_of_ne h22 with h | h
            · rw [show (xVar v₂ * yVar u₂ - xVar u₂ * yVar v₂ : MvPolynomial (V ⊕ V) K) =
                  -(xVar u₂ * yVar v₂ - xVar v₂ * yVar u₂) by ring, MonomialOrder.degree_neg,
                degree_skewTwoGen K h]; simp [ne_of_lt hu]
            · rw [degree_skewTwoGen K h]; simp [ne_of_lt (lt_trans hu1v1 hv)]
          simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
            Sum.inl.injEq, (ne_of_lt hu1v1).symm, (ne_of_lt (lt_trans hu1v1 hv)).symm, hd2,
            add_zero] at hu1; omega
        obtain ⟨R₁, hR₁, hR₁sup⟩ := exists_path_support_subset_union P Q hzP hzQ
          P.start_mem_support Q.start_mem_support
        let R₂ := ((P.dropUntil z hzP).reverse.append (Q.dropUntil z hzQ)).toPath
        rw [show (lssOrder V).sPolynomial (gEvenPath T K P ∅) (gEvenPath T K Q ∅) = f₁ + f₂ by
          rw [sPoly_even_even_empty_eq hu hv, hL1, hL2]; dsimp only [f₁, f₂]
          simp only [monomial_add_single_mul, xVar_apply, yVar_apply]; ring]
        refine isRemainder_zero_add ?_ ?_ fun _ ↦ (degree_add_bounds_of_ne
          (mul_ne_zero (by simp) (skewTwoGen_ne_zero K hu1v1))
          (mul_ne_zero (by simp) hne2) hdeg_ne).2
        · refine rem_even_of_mode hG_even R₁ hR₁ h11
            ((even_length_iff_coloringTwo_eq hT R₁).mpr hcol) _ (Or.inl fun w hw ↦ ?_)
          have ⟨hwR, hwu1, hwv1⟩ := mem_interiorVertices.mp hw
          have hlt := hℓ.lt_max_endpoints_of_mem_interiorVertices hR₁ hw
          rw [max_eq_right ((hord _ _).mp hu1v1).le] at hlt
          have hwv2 : w ≠ v₂ := fun heq ↦ absurd (heq ▸ hlt) (not_lt_of_gt ((hord _ _).mp hv))
          by_cases hwu2 : w = u₂
          · subst hwu2; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
          · exact hG₀_inr (one_le_sup_even_even_y K hu hv ((hR₁sup w hwR).imp
              (⟨·, hwu1⟩) (⟨·, hwv1⟩))) hwu2 hwv2
        · have hR₂ev : Even R₂.1.reverse.length := by
            rw [SimpleGraph.Walk.length_reverse, even_length_iff_coloringTwo_eq hT R₂.1]
            exact ((even_length_iff_coloringTwo_eq hT P).mp hPev).symm.trans
              (hcol.trans ((even_length_iff_coloringTwo_eq hT Q).mp hQev))
          refine rem_even_of_mode hG_even R₂.1.reverse R₂.2.reverse (Ne.symm h22) hR₂ev
            _ (Or.inl fun w hw ↦ ?_)
          rw [interiorVertices_reverse] at hw
          have ⟨hwR, hwu2, hwv2⟩ := mem_interiorVertices.mp hw
          by_cases hwu1 : w = u₁
          · subst hwu1; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
          · have hwPQ : w ∈ (P.dropUntil z hzP).support ∨ w ∈ (Q.dropUntil z hzQ).support := by
              have hw' := SimpleGraph.Walk.support_toPath_subset_support _ hwR
              simp only [SimpleGraph.Walk.support_append, List.mem_append,
                SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw'
              exact hw'.imp id List.mem_of_mem_tail
            refine hG₀_inr ?_ hwu2 hwv2
            by_cases hwv1 : w = v₁
            · subst hwv1; exact one_le_sup_even_even_y K hu hv (Or.inl ⟨hwPQ.elim
                (fun h ↦ P.support_dropUntil_subset_support hzP h)
                (fun h ↦ by_cases (fun hzv : z = w ↦ hzv ▸ hzP)
                  (fun hzv ↦ absurd h (not_mem_dropUntil_start hQ hzQ hzv))), hwu1⟩)
            · exact one_le_sup_even_even_y K hu hv (hwPQ.imp
                (fun h ↦ ⟨P.support_dropUntil_subset_support hzP h, hwu1⟩)
                (fun h ↦ ⟨Q.support_dropUntil_subset_support hzQ h, hwv1⟩))
      · let f₁ : MvPolynomial (V ⊕ V) K :=
          MvPolynomial.monomial (G₀ + Finsupp.single (Sum.inr u₂) 1 +
            Finsupp.single (Sum.inr v₁) 1) 1 * (xVar u₁ * xVar v₂ + yVar u₁ * yVar v₂)
        let f₂ : MvPolynomial (V ⊕ V) K :=
          MvPolynomial.monomial (G₀ + Finsupp.single (Sum.inr u₁) 1 +
            Finsupp.single (Sum.inr v₂) 1) 1 * (xVar u₂ * xVar v₁ + yVar u₂ * yVar v₁)
        have hdeg_ne : (lssOrder V).degree f₁ ≠ (lssOrder V).degree f₂ := fun heq ↦ by
          have hu1 := congrArg (fun d : V ⊕ V →₀ ℕ ↦ d (Sum.inl u₁)) heq; dsimp only [f₁, f₂] at hu1
          rw [lssOrder_degree_monomial_mul_of_ne_zero _ (lssTwoGen_binomial_ne_zero K u₁ v₂),
            lssOrder_degree_monomial_mul_of_ne_zero _ (lssTwoGen_binomial_ne_zero K u₂ v₁),
            degree_lssTwoGen_binomial, degree_lssTwoGen_binomial] at hu1
          simp [(ne_of_lt hu).symm, Ne.symm h11] at hu1
        obtain ⟨R₁, hR₁, hR₁sup⟩ := exists_path_support_subset_union P Q hzP hzQ
          P.start_mem_support Q.end_mem_support
        obtain ⟨R₂, hR₂, hR₂sup⟩ := exists_path_support_subset_union P Q hzP hzQ
          P.end_mem_support Q.start_mem_support
        rw [show (lssOrder V).sPolynomial (gEvenPath T K P ∅) (gEvenPath T K Q ∅) = f₁ - f₂ by
          rw [sPoly_even_even_empty_eq hu hv, hL1, hL2]; dsimp only [f₁, f₂]
          simp only [monomial_add_single_mul, xVar_apply, yVar_apply]; ring]
        refine isRemainder_zero_sub ?_ ?_ fun _ ↦ (degree_sub_bounds_of_ne
          (mul_ne_zero (by simp) (lssTwoGen_binomial_ne_zero K u₁ v₂))
          (mul_ne_zero (by simp) (lssTwoGen_binomial_ne_zero K u₂ v₁)) hdeg_ne).2
        · refine rem_odd_of_mode hG_odd R₁ hR₁ (ne_of_lt (lt_trans hu1v1 hv))
            ((odd_length_iff_coloringTwo_ne hT R₁).mpr fun h ↦
              hcol (h.trans ((even_length_iff_coloringTwo_eq hT Q).mp hQev).symm)) _
            (Or.inl fun w hw ↦ ?_)
          have ⟨hwR, hwu1, hwv2⟩ := mem_interiorVertices.mp hw
          by_cases hwv1 : w = v₁; · subst hwv1; simp
          · by_cases hwu2 : w = u₂
            · subst hwu2; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
            · exact hG₀_inr (one_le_sup_even_even_y K hu hv ((hR₁sup w hwR).imp
                (⟨·, hwu1⟩) (⟨·, hwv1⟩))) hwu2 hwv2
        · refine rem_odd_of_mode hG_odd R₂ hR₂ (fun h ↦
            hcol (h ▸ (even_length_iff_coloringTwo_eq hT P).mp hPev))
            ((odd_length_iff_coloringTwo_ne hT R₂).mpr fun h ↦
              hcol (((even_length_iff_coloringTwo_eq hT P).mp hPev).trans h)) _
            (Or.inl fun w hw ↦ ?_)
          have ⟨hwR, hwu2, hwv1⟩ := mem_interiorVertices.mp hw
          by_cases hwu1 : w = u₁
          · subst hwu1; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
          · by_cases hwv2 : w = v₂; · subst hwv2; simp
            · exact hG₀_inr (one_le_sup_even_even_y K hu hv ((hR₂sup w hwR).imp
                (⟨·, hwu1⟩) (⟨·, hwv1⟩))) hwu2 hwv2

private lemma groebnerBasis_ascendingTreeGroebnerSet_aux {V : Type*} {n : ℕ} {T : SimpleGraph V}
    (K : Type*) [Field K] [LinearOrder V] [WellFoundedGT V] {ℓ : V ≃ Fin n}
    (hℓ : IsAscendingLabeling T ℓ) (hord : ∀ a b : V, a < b ↔ ℓ a < ℓ b) :
    (lssOrder V).IsGroebnerBasis (ascendingTreeGroebnerSet T K) (lssTwoIdeal T K) := by
  have hT := hℓ.isTree; rw [← ideal_span_ascendingTreeGroebnerSet_eq_lssTwoIdeal T K]
  refine MonomialOrder.isGroebnerBasis_span_of_isRemainder_sPolynomial_zero_of_not_disjoint
    (fun g hg _ ↦ ?_) (fun g₁ hg₁ g₂ hg₂ hne hnd ↦ ?_)
  · rcases (mem_ascendingTreeGroebnerSet_iff T K).mp hg with
      ⟨u, v, P, _, huv, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · rw [leadingCoeff_gOddPath]; exact isUnit_one
    · rw [leadingCoeff_gEvenPath T K huv]; exact isUnit_one
  · have hG_odd : ∀ {a b : V} (R : T.Walk a b), R.IsPath → a < b → Odd R.length →
        gOddPath T K R ∈ ascendingTreeGroebnerSet T K := fun R hR hab ho ↦
      (mem_ascendingTreeGroebnerSet_iff T K).mpr ⟨_, _, R, hR, hab, Or.inl ⟨ho, rfl⟩⟩
    have hG_even : ∀ {a b : V} (R : T.Walk a b), R.IsPath → a < b → Even R.length →
        gEvenPath T K R ∅ ∈ ascendingTreeGroebnerSet T K := fun R hR hab he ↦
      (mem_ascendingTreeGroebnerSet_iff T K).mpr ⟨_, _, R, hR, hab, Or.inr ⟨he, rfl⟩⟩
    rw [mem_ascendingTreeGroebnerSet_iff] at hg₁ hg₂
    rcases hg₁ with ⟨u₁, u₂, P, hP, hu, ⟨hPodd, rfl⟩ | ⟨hPev, rfl⟩⟩ <;>
      rcases hg₂ with ⟨v₁, v₂, Q, hQ, hv, ⟨hQodd, rfl⟩ | ⟨hQev, rfl⟩⟩
    · exact sPoly_odd_odd hT hG_odd hG_even hP hQ hu hv hPodd hQodd hne hnd
    · exact sPoly_odd_even hT hG_odd hG_even (Or.inl rfl) hP hQ hu hv hPodd hQev
        (isOddSubset_empty Q) hnd
    · rw [MonomialOrder.isRemainder_sPolynomial_zero_comm]
      exact sPoly_odd_even hT hG_odd hG_even (Or.inl rfl) hQ hP hv hu hQodd hPev
        (isOddSubset_empty P) fun h ↦ hnd h.symm
    · rcases le_total u₁ v₁ with huv | hvu
      · exact sPoly_even_even_ascending hℓ hord hG_odd hG_even hP hQ hu hv huv hPev hQev hnd
      · rw [MonomialOrder.isRemainder_sPolynomial_zero_comm]
        exact sPoly_even_even_ascending hℓ hord hG_odd hG_even hQ hP hv hu hvu hQev hPev
          fun h ↦ hnd h.symm

/-- **Corollary 2.2 (`main.tex:397–412`)**: If `T` on `Fin n` has ascending labeling
`Equiv.refl (Fin n)`, then `ascendingTreeGroebnerSet T K` is a Gröbner basis of `lssTwoIdeal T K`
under `lssOrder (Fin n)`. -/
theorem groebnerBasis_ascendingTreeGroebnerSet {n : ℕ} {T : SimpleGraph (Fin n)} (K : Type*)
    [Field K] (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) :
    (lssOrder (Fin n)).IsGroebnerBasis (ascendingTreeGroebnerSet T K) (lssTwoIdeal T K) :=
  groebnerBasis_ascendingTreeGroebnerSet_aux K hℓ fun _ _ ↦ Iff.rfl

/-- **Corollary 2.2 (general labeled form)**: For any tree `T` with ascending labeling
`ℓ : V ≃ Fin n`, `ascendingTreeGroebnerSet T K` (under the `ℓ`-induced vertex order) is a Gröbner
basis of `lssTwoIdeal T K` with respect to `lssOrderOfLabeling ℓ`. -/
theorem groebnerBasis_ascendingTreeGroebnerSet_of_labeling {V : Type*} {n : ℕ}
    {T : SimpleGraph V} (K : Type*) [Field K] {ℓ : V ≃ Fin n}
    (hℓ : IsAscendingLabeling T ℓ) :
    let _ : LinearOrder V := LinearOrder.lift' ℓ ℓ.injective
    (lssOrderOfLabeling ℓ).IsGroebnerBasis (ascendingTreeGroebnerSet T K) (lssTwoIdeal T K) := by
  let _ : LinearOrder V := LinearOrder.lift' ℓ ℓ.injective
  have _ : Finite V := Finite.of_equiv (Fin n) ℓ.symm
  exact isGroebnerBasis_congr_lt
    (lssOrder_lt_iff_lssOrderOfLabeling_lt ℓ fun _ _ ↦ Iff.rfl)
    (groebnerBasis_ascendingTreeGroebnerSet_aux K hℓ fun _ _ ↦ Iff.rfl)

/-- For an ascendingly labeled tree `T` on `Fin n`, the initial ideal of `lssTwoIdeal T K` under
`lssOrder (Fin n)` coincides with `ascendingInitialIdeal T K`. -/
theorem initialIdeal_lssTwoIdeal_eq_ascendingInitialIdeal {n : ℕ} {T : SimpleGraph (Fin n)}
    (K : Type*) [Field K] (hℓ : IsAscendingLabeling T (Equiv.refl (Fin n))) :
    (lssOrder (Fin n)).initialIdeal (lssTwoIdeal T K) = ascendingInitialIdeal T K := by
  rw [(groebnerBasis_ascendingTreeGroebnerSet K hℓ).initialIdeal_eq_span,
    ascendingInitialIdeal_def]

end Corollary22

/-! ### 2. Section 2 Reduced Gröbner Basis Examples (`main.tex:414–424`) -/

section Examples

private lemma interiorVertices_cons_nil {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) : interiorVertices (SimpleGraph.Walk.cons hadj .nil) = ∅ := by
  ext w; simp [mem_interiorVertices]; tauto

private lemma interiorVertices_cons_cons_nil {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u a v : V} (h1 : G.Adj u a) (h2 : G.Adj a v) :
    interiorVertices (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil)) = {a} := by
  ext w; simp only [mem_interiorVertices, SimpleGraph.Walk.support_cons,
    SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_singleton]
  exact ⟨fun ⟨hw, hu, hv⟩ ↦ by rcases hw with rfl | rfl | rfl <;> [tauto; rfl; tauto],
    fun h ↦ by subst h; exact ⟨Or.inr (Or.inl rfl), (G.ne_of_adj h1).symm, G.ne_of_adj h2⟩⟩

private lemma mem_pair_of_le {α : Type*} {A : α →₀ ℕ} {a b x : α}
    (h : A ≤ Finsupp.single a 1 + Finsupp.single b 1) (hx : 1 ≤ A x) : x = a ∨ x = b := by
  classical
  have h1 := hx.trans (h x)
  simp only [Finsupp.add_apply, Finsupp.single_apply] at h1; split_ifs at h1 <;> tauto

private lemma mem_triple_of_le {α : Type*} {A : α →₀ ℕ} {a b c x : α}
    (h : A ≤ Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) (hx : 1 ≤ A x) :
    x = a ∨ x = b ∨ x = c := by
  classical
  have h1 := hx.trans (h x)
  simp only [Finsupp.add_apply, Finsupp.single_apply] at h1; split_ifs at h1 <;> tauto

private lemma monic_lssTwoGen_binomial {V K : Type*} [Field K] [LinearOrder V] [WellFoundedGT V]
    (u v : V) :
    (lssOrder V).Monic (xVar u * xVar v + yVar u * yVar v : MvPolynomial (V ⊕ V) K) := by
  classical
  change (xVar u * xVar v + yVar u * yVar v : MvPolynomial (V ⊕ V) K).coeff _ = 1
  rw [degree_lssTwoGen_binomial]
  simp only [xVar_apply, yVar_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial, ↓reduceIte]
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim
    (by have := DFunLike.congr_fun h (Sum.inl u); simp at this; omega), add_zero]

private lemma degree_triple_skew {V K : Type*} [Field K] [LinearOrder V] [WellFoundedGT V]
    {u m v : V} (huv : u < v) :
    (lssOrder V).degree (xVar u * yVar m * yVar v - yVar u * yVar m * xVar v :
        MvPolynomial (V ⊕ V) K) =
      Finsupp.single (Sum.inl u) 1 + Finsupp.single (Sum.inr m) 1 +
        Finsupp.single (Sum.inr v) 1 ∧
    (lssOrder V).Monic (xVar u * yVar m * yVar v - yVar u * yVar m * xVar v :
        MvPolynomial (V ⊕ V) K) ∧
    (xVar u * yVar m * yVar v - yVar u * yVar m * xVar v : MvPolynomial (V ⊕ V) K) ≠ 0 := by
  rw [show (xVar u * yVar m * yVar v - yVar u * yVar m * xVar v : MvPolynomial (V ⊕ V) K) =
      MvPolynomial.monomial (Finsupp.single (Sum.inr m) 1) 1 *
        (xVar u * yVar v - xVar v * yVar u) by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp), map_one, one_mul, pow_one,
      ← yVar_apply]; ring]
  have hne := skewTwoGen_ne_zero K huv
  have hmon : (lssOrder V).Monic (xVar u * yVar v - xVar v * yVar u : MvPolynomial (V ⊕ V) K) := by
    classical
    change (xVar u * yVar v - xVar v * yVar u : MvPolynomial (V ⊕ V) K).coeff _ = 1
    rw [degree_skewTwoGen K huv]
    simp only [xVar_apply, yVar_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_monomial, ↓reduceIte]
    rw [ite_eq_right_iff.mpr (fun h ↦ by
      have := DFunLike.congr_fun h (Sum.inl u); simp [huv.ne] at this), sub_zero]
  refine ⟨?_, ?_, mul_ne_zero (by simp) hne⟩
  · rw [lssOrder_degree_monomial_mul_of_ne_zero _ hne, degree_skewTwoGen K huv, add_left_comm,
      ← add_assoc]
  · exact (show (lssOrder V).Monic (MvPolynomial.monomial (Finsupp.single (Sum.inr m) 1) (1 : K))
      from by simp [MonomialOrder.Monic]).mul hmon

private lemma bin_support_eq {V K : Type*} [CommRing K] {a b : V} {c : V ⊕ V →₀ ℕ}
    (hc : c ∈ (xVar a * xVar b + yVar a * yVar b : MvPolynomial (V ⊕ V) K).support) :
    c = Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inl b) 1 ∨
      c = Finsupp.single (Sum.inr a) 1 + Finsupp.single (Sum.inr b) 1 := by
  classical
  simp only [xVar_apply, yVar_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    one_mul] at hc
  rcases Finset.mem_union.mp (MvPolynomial.support_add hc) with h | h <;>
    simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h)]

private lemma triple_support_eq {V K : Type*} [CommRing K] {a m b : V} {c : V ⊕ V →₀ ℕ}
    (hc : c ∈ (xVar a * yVar m * yVar b - yVar a * yVar m * xVar b :
      MvPolynomial (V ⊕ V) K).support) :
    c = Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inr m) 1 +
        Finsupp.single (Sum.inr b) 1 ∨
      c = Finsupp.single (Sum.inr a) 1 + Finsupp.single (Sum.inr m) 1 +
        Finsupp.single (Sum.inl b) 1 := by
  classical
  simp only [xVar_apply, yVar_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    one_mul] at hc
  rcases Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ hc) with h | h <;>
    simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h)]

private lemma eq_of_deg_bin_le_bin {V K : Type*} [Field K] [LinearOrder V] [WellFoundedGT V]
    {a b a' b' : V} (hab : a < b) (hab' : a' < b') {c : V ⊕ V →₀ ℕ}
    (hc : c ∈ (xVar a * xVar b + yVar a * yVar b : MvPolynomial (V ⊕ V) K).support)
    (hle : (lssOrder V).degree (xVar a' * xVar b' + yVar a' * yVar b' :
      MvPolynomial (V ⊕ V) K) ≤ c) : a' = a ∧ b' = b := by
  rw [degree_lssTwoGen_binomial] at hle
  rcases bin_support_eq hc with rfl | rfl
  · have h1 := mem_pair_of_le hle (x := Sum.inl a') (by simp)
    have h2 := mem_pair_of_le hle (x := Sum.inl b') (by simp)
    simp only [Sum.inl.injEq] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd hab' (lt_irrefl _) |
        exact absurd (hab.trans hab') (lt_irrefl _)
  · have := mem_pair_of_le hle (x := Sum.inl a') (by simp); simp at this

private lemma not_deg_triple_le_bin {V K : Type*} [Field K] [LinearOrder V] [WellFoundedGT V]
    {a b a' m' b' : V} (hab' : a' < b') {c : V ⊕ V →₀ ℕ}
    (hc : c ∈ (xVar a * xVar b + yVar a * yVar b : MvPolynomial (V ⊕ V) K).support)
    (hle : (lssOrder V).degree (xVar a' * yVar m' * yVar b' - yVar a' * yVar m' * xVar b' :
      MvPolynomial (V ⊕ V) K) ≤ c) : False := by
  rw [(degree_triple_skew hab').1] at hle
  rcases bin_support_eq hc with rfl | rfl
  · have := mem_pair_of_le hle (x := Sum.inr m') (by simp [Finsupp.add_apply]); simp at this
  · have := mem_pair_of_le hle (x := Sum.inl a') (by simp); simp at this

private lemma not_deg_bin_le_triple {V K : Type*} [Field K] [LinearOrder V] [WellFoundedGT V]
    {a m b a' b' : V} (hab' : a' < b') {c : V ⊕ V →₀ ℕ}
    (hc : c ∈ (xVar a * yVar m * yVar b - yVar a * yVar m * xVar b :
      MvPolynomial (V ⊕ V) K).support)
    (hle : (lssOrder V).degree (xVar a' * xVar b' + yVar a' * yVar b' :
      MvPolynomial (V ⊕ V) K) ≤ c) : False := by
  rw [degree_lssTwoGen_binomial] at hle
  rcases triple_support_eq hc with rfl | rfl <;>
    have h1 := mem_triple_of_le hle (x := Sum.inl a') (by simp) <;>
    have h2 := mem_triple_of_le hle (x := Sum.inl b') (by simp) <;>
    simp only [Sum.inl.injEq, reduceCtorEq, or_false, false_or] at h1 h2 <;>
    exact hab'.ne (h1.trans h2.symm)

private lemma triple_triple_cases {V K : Type*} [Field K] [LinearOrder V] [WellFoundedGT V]
    {a m b a' m' b' : V} (hab' : a' < b') (hmb' : m' ≠ b') {c : V ⊕ V →₀ ℕ}
    (hc : c ∈ (xVar a * yVar m * yVar b - yVar a * yVar m * xVar b :
      MvPolynomial (V ⊕ V) K).support)
    (hle : (lssOrder V).degree (xVar a' * yVar m' * yVar b' - yVar a' * yVar m' * xVar b' :
      MvPolynomial (V ⊕ V) K) ≤ c) :
    (a' = a ∧ ((m' = m ∧ b' = b) ∨ (m' = b ∧ b' = m))) ∨
      (a' = b ∧ ((m' = a ∧ b' = m) ∨ (m' = m ∧ b' = a))) := by
  have solve {y z : V} (hy : m' = y ∨ m' = z) (hz : b' = y ∨ b' = z) :
      (m' = y ∧ b' = z) ∨ (m' = z ∧ b' = y) := by
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      first | exact absurd rfl hmb' | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
  rw [(degree_triple_skew hab').1] at hle
  rcases triple_support_eq hc with rfl | rfl <;>
  · have ha' := mem_triple_of_le hle (x := Sum.inl a') (by simp)
    have hm' := mem_triple_of_le hle (x := Sum.inr m') (by simp [Finsupp.add_apply])
    have hb' := mem_triple_of_le hle (x := Sum.inr b') (by simp)
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_or, or_false] at ha' hm' hb'
    first | exact Or.inl ⟨ha', solve hm' hb'⟩ | exact Or.inr ⟨ha', solve hm' hb'⟩

/-- Reduced Gröbner basis candidate set for the star graph `S_n` with central vertex `0 : Fin n`
(repaired from literal center `2` in `main.tex:417–419`). -/
noncomputable def starZeroGroebnerSet (n : ℕ) [NeZero n] (K : Type*) [CommRing K] :
    Set (MvPolynomial (Fin n ⊕ Fin n) K) :=
  {f | (∃ i : Fin n, 0 < i ∧ f = xVar 0 * xVar i + yVar 0 * yVar i) ∨
    (∃ i j : Fin n, 0 < i ∧ i < j ∧
      f = xVar i * yVar 0 * yVar j - xVar j * yVar 0 * yVar i)}

/-- Definitional equation for `starZeroGroebnerSet`. -/
theorem starZeroGroebnerSet_def (n : ℕ) [NeZero n] (K : Type*) [CommRing K] :
    starZeroGroebnerSet n K =
      {f | (∃ i : Fin n, 0 < i ∧ f = xVar 0 * xVar i + yVar 0 * yVar i) ∨
        (∃ i j : Fin n, 0 < i ∧ i < j ∧
          f = xVar i * yVar 0 * yVar j - xVar j * yVar 0 * yVar i)} := by rfl

/-- Membership characterization for `starZeroGroebnerSet`. -/
@[simp, grind =]
theorem mem_starZeroGroebnerSet_iff (n : ℕ) [NeZero n] (K : Type*) [CommRing K]
    {f : MvPolynomial (Fin n ⊕ Fin n) K} :
    f ∈ starZeroGroebnerSet n K ↔
      (∃ i : Fin n, 0 < i ∧ f = xVar 0 * xVar i + yVar 0 * yVar i) ∨
        (∃ i j : Fin n, 0 < i ∧ i < j ∧
          f = xVar i * yVar 0 * yVar j - xVar j * yVar 0 * yVar i) := Iff.rfl

/-- For `SimpleGraph.starGraph (0 : Fin n)`, `ascendingTreeGroebnerSet` simplifies to
`starZeroGroebnerSet n K`. -/
theorem ascendingTreeGroebnerSet_starGraph_zero (n : ℕ) [NeZero n] (K : Type*) [CommRing K] :
    ascendingTreeGroebnerSet (SimpleGraph.starGraph (0 : Fin n)) K = starZeroGroebnerSet n K := by
  ext f; rw [mem_ascendingTreeGroebnerSet_iff, mem_starZeroGroebnerSet_iff]; constructor
  · rintro ⟨u, v, P, hP, huv, hcase⟩; cases P with
    | nil => exact absurd rfl huv.ne
    | @cons _ a _ hadj1 Q => cases Q with
      | nil =>
        have hu0 : u = 0 := (SimpleGraph.starGraph_adj.mp hadj1).2.resolve_right
          (ne_of_gt (lt_of_le_of_lt (Fin.zero_le u) huv))
        subst hu0; rcases hcase with ⟨_, rfl⟩ | ⟨hev, _⟩
        · exact Or.inl ⟨v, huv, by simp [gOddPath_def, interiorVertices_cons_nil hadj1]⟩
        · simp at hev
      | @cons _ b _ hadj2 R => cases R with
        | nil =>
          have ha0 : a = 0 := (SimpleGraph.starGraph_adj.mp hadj2).2.resolve_right
            (ne_of_gt (lt_of_le_of_lt (Fin.zero_le u) huv))
          subst ha0; rcases hcase with ⟨hodd, _⟩ | ⟨_, rfl⟩
          · exact absurd (by decide : Even 2) (Nat.not_even_iff_odd.mpr hodd)
          · refine Or.inr ⟨u, v, lt_of_le_of_ne (Fin.zero_le u)
              (SimpleGraph.starGraph_adj.mp hadj1).1.symm, huv, ?_⟩
            simp [gEvenPath_def, interiorVertices_cons_cons_nil hadj1 hadj2]; ring
        | @cons _ c _ hadj3 S =>
          exfalso; have ha_nm := (List.nodup_cons.mp (List.nodup_cons.mp hP.support_nodup).2).1
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at ha_nm
          by_cases ha0 : a = 0
          · subst ha0; exact (SimpleGraph.starGraph_adj.mp hadj3).2.elim
              (fun h ↦ ha_nm.1 h.symm) (fun h ↦ ha_nm.2 (h ▸ S.start_mem_support))
          · have hu_nm := (List.nodup_cons.mp hP.support_nodup).1
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hu_nm
            exact hu_nm.2.1 (((SimpleGraph.starGraph_adj.mp hadj1).2.resolve_right ha0).trans
              ((SimpleGraph.starGraph_adj.mp hadj2).2.resolve_left ha0).symm)
  · rintro (⟨i, hi, rfl⟩ | ⟨i, j, hi, hij, rfl⟩)
    · let hadj := SimpleGraph.starGraph_center_adj hi.ne
      exact ⟨0, i, .cons hadj .nil, (SimpleGraph.Walk.isPath_def _).mpr (by simp [hi.ne]), hi,
        Or.inl ⟨by simp, by simp [gOddPath_def, interiorVertices_cons_nil hadj]⟩⟩
    · have hi0 : i ≠ 0 := hi.ne'; have hj0 : 0 ≠ j := (hi.trans hij).ne
      let hadj1 := SimpleGraph.starGraph_center_adj' hi0.symm
      let hadj2 := SimpleGraph.starGraph_center_adj hj0
      refine ⟨i, j, .cons hadj1 (.cons hadj2 .nil),
        (SimpleGraph.Walk.isPath_def _).mpr (by simp [hi0, hij.ne, hj0]), hij,
        Or.inr ⟨by simp, ?_⟩⟩
      simp [gEvenPath_def, interiorVertices_cons_cons_nil hadj1 hadj2]; ring

/-- **Section 2, Example (i) (`main.tex:417–419`, center `0`)**: `starZeroGroebnerSet n K` is
the reduced monic Gröbner basis of `lssTwoIdeal (SimpleGraph.starGraph (0 : Fin n)) K` under
`lssOrder (Fin n)`. -/
theorem isReducedGroebnerBasis_starGraph_zero (n : ℕ) [NeZero n] (K : Type*) [Field K] :
    (lssOrder (Fin n)).IsReducedGroebnerBasis (starZeroGroebnerSet n K)
      (lssTwoIdeal (SimpleGraph.starGraph (0 : Fin n)) K) := by
  have hGB : (lssOrder (Fin n)).IsGroebnerBasis (starZeroGroebnerSet n K)
      (lssTwoIdeal (SimpleGraph.starGraph (0 : Fin n)) K) :=
    ascendingTreeGroebnerSet_starGraph_zero n K ▸
      groebnerBasis_ascendingTreeGroebnerSet K (isAscendingLabeling_starGraph n)
  have hstar (i j : Fin n) :
      (xVar i * yVar 0 * yVar j - xVar j * yVar 0 * yVar i : MvPolynomial (Fin n ⊕ Fin n) K) =
      xVar i * yVar 0 * yVar j - yVar i * yVar 0 * xVar j := by ring
  refine ⟨hGB, ?_, ?_, ?_⟩
  · rintro g hg; rcases (mem_starZeroGroebnerSet_iff n K).mp hg with
      ⟨i, _, rfl⟩ | ⟨i, j, _, hij, rfl⟩
    · exact lssTwoGen_binomial_ne_zero K 0 i
    · rw [hstar]; exact (degree_triple_skew hij).2.2
  · rintro g hg; rcases (mem_starZeroGroebnerSet_iff n K).mp hg with
      ⟨i, _, rfl⟩ | ⟨i, j, _, hij, rfl⟩
    · exact monic_lssTwoGen_binomial 0 i
    · rw [hstar]; exact (degree_triple_skew hij).2.1
  · rintro g hg c hc h hh hne hle; rw [mem_starZeroGroebnerSet_iff] at hg hh
    rcases hg with ⟨i, hi, rfl⟩ | ⟨i, j, hi, hij, rfl⟩ <;>
      rcases hh with ⟨i', hi', rfl⟩ | ⟨i', j', hi', hij', rfl⟩
    · obtain ⟨_, rfl⟩ := eq_of_deg_bin_le_bin hi hi' hc hle; exact hne rfl
    · rw [hstar] at hle; exact not_deg_triple_le_bin hij' hc hle
    · rw [hstar] at hc; exact not_deg_bin_le_triple hi' hc hle
    · rw [hstar] at hc hle; rw [hstar i j, hstar i' j'] at hne
      rcases triple_triple_cases hij' (hi'.trans hij').ne hc hle with
        ⟨rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨rfl, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
      · exact hne rfl
      all_goals first | exact absurd hij' (not_lt.mpr (Fin.zero_le _)) |
        exact absurd (hij.trans hij') (lt_irrefl _)

/-- Reduced Gröbner basis candidate set for the path graph `P_n` (`main.tex:420–423`). -/
noncomputable def pathGroebnerSet (n : ℕ) (K : Type*) [CommRing K] :
    Set (MvPolynomial (Fin n ⊕ Fin n) K) :=
  {f | (∃ i j : Fin n, i.val + 1 = j.val ∧ f = xVar i * xVar j + yVar i * yVar j) ∨
    (∃ i j k : Fin n, i.val + 1 = j.val ∧ j.val + 1 = k.val ∧
      f = xVar i * yVar j * yVar k - yVar i * yVar j * xVar k)}

/-- Definitional equation for `pathGroebnerSet`. -/
theorem pathGroebnerSet_def (n : ℕ) (K : Type*) [CommRing K] :
    pathGroebnerSet n K =
      {f | (∃ i j : Fin n, i.val + 1 = j.val ∧ f = xVar i * xVar j + yVar i * yVar j) ∨
        (∃ i j k : Fin n, i.val + 1 = j.val ∧ j.val + 1 = k.val ∧
          f = xVar i * yVar j * yVar k - yVar i * yVar j * xVar k)} := by rfl

/-- Membership characterization for `pathGroebnerSet`. -/
@[simp, grind =]
theorem mem_pathGroebnerSet_iff (n : ℕ) (K : Type*) [CommRing K]
    {f : MvPolynomial (Fin n ⊕ Fin n) K} :
    f ∈ pathGroebnerSet n K ↔
      (∃ i j : Fin n, i.val + 1 = j.val ∧ f = xVar i * xVar j + yVar i * yVar j) ∨
        (∃ i j k : Fin n, i.val + 1 = j.val ∧ j.val + 1 = k.val ∧
          f = xVar i * yVar j * yVar k - yVar i * yVar j * xVar k) := Iff.rfl

private lemma pathGraph_mem_support_of_le {n : ℕ} {a b x : Fin n}
    (W : (SimpleGraph.pathGraph n).Walk a b) (hax : a ≤ x) (hxb : x ≤ b) : x ∈ W.support := by
  induction W with
  | nil => rw [le_antisymm hax hxb]; exact List.mem_cons_self
  | @cons a c b hadj W' ih =>
    rcases eq_or_lt_of_le hax with rfl | _
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (Fin.le_def.mpr (by
        rcases SimpleGraph.pathGraph_adj.mp hadj with h | h <;> omega)) hxb)

private lemma pathGraph_step_eq_of_isPath {n : ℕ} {u a v : Fin n}
    {hadj : (SimpleGraph.pathGraph n).Adj u a} {Q : (SimpleGraph.pathGraph n).Walk a v}
    (hP : (SimpleGraph.Walk.cons hadj Q).IsPath) (huv : u < v) : u.val + 1 = a.val := by
  rcases SimpleGraph.pathGraph_adj.mp hadj with h | h
  · exact h
  · exact absurd (pathGraph_mem_support_of_le Q (Fin.le_def.mpr (by omega)) huv.le)
      (List.nodup_cons.mp hP.support_nodup).1

private lemma pathGroebnerSet_subset_ascending (n : ℕ) (K : Type*) [CommRing K] :
    pathGroebnerSet n K ⊆ ascendingTreeGroebnerSet (SimpleGraph.pathGraph n) K := by
  intro f hf; rw [mem_pathGroebnerSet_iff] at hf; rw [mem_ascendingTreeGroebnerSet_iff]
  rcases hf with ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hjk, rfl⟩
  · have hij_lt : i < j := Fin.lt_def.mpr (by omega)
    let hadj := SimpleGraph.pathGraph_adj.mpr (Or.inl hij)
    exact ⟨i, j, .cons hadj .nil, (SimpleGraph.Walk.isPath_def _).mpr (by simp [hij_lt.ne]),
      hij_lt, Or.inl ⟨by simp, by simp [gOddPath_def, interiorVertices_cons_nil hadj]⟩⟩
  · have hij_lt : i < j := Fin.lt_def.mpr (by omega)
    have hjk_lt : j < k := Fin.lt_def.mpr (by omega)
    have hik_lt : i < k := hij_lt.trans hjk_lt
    let hadj1 := SimpleGraph.pathGraph_adj.mpr (Or.inl hij)
    let hadj2 := SimpleGraph.pathGraph_adj.mpr (Or.inl hjk)
    refine ⟨i, k, .cons hadj1 (.cons hadj2 .nil),
      (SimpleGraph.Walk.isPath_def _).mpr (by simp [hij_lt.ne, hik_lt.ne, hjk_lt.ne]),
      hik_lt, Or.inr ⟨by simp, ?_⟩⟩
    simp [gEvenPath_def, interiorVertices_cons_cons_nil hadj1 hadj2]; ring

/-- **Section 2, Example (ii) (`main.tex:420–423`)**: `pathGroebnerSet n K` is the reduced monic
Gröbner basis of `lssTwoIdeal (SimpleGraph.pathGraph n) K` under `lssOrder (Fin n)`. -/
theorem isReducedGroebnerBasis_pathGraph (n : ℕ) (K : Type*) [Field K] :
    (lssOrder (Fin n)).IsReducedGroebnerBasis (pathGroebnerSet n K)
      (lssTwoIdeal (SimpleGraph.pathGraph n) K) := by
  by_cases hn : n = 0
  · subst hn; rw [show pathGroebnerSet 0 K = ∅ by ext f; simp [mem_pathGroebnerSet_iff],
      lssTwoIdeal_def, show {f : MvPolynomial (Fin 0 ⊕ Fin 0) K |
        ∃ u v : Fin 0, (SimpleGraph.pathGraph 0).Adj u v ∧ f = lssTwoGen u v} = ∅ by ext; simp,
      Ideal.span_empty]; exact MonomialOrder.isReducedGroebnerBasis_empty (lssOrder (Fin 0))
  · have hGB_asc := groebnerBasis_ascendingTreeGroebnerSet K (isAscendingLabeling_pathGraph hn)
    have hsub := pathGroebnerSet_subset_ascending n K
    have hdiff : ascendingTreeGroebnerSet (SimpleGraph.pathGraph n) K \
        (ascendingTreeGroebnerSet (SimpleGraph.pathGraph n) K \ pathGroebnerSet n K) =
        pathGroebnerSet n K := Set.ext fun _ ↦
      ⟨fun ⟨h1, h2⟩ ↦ by_contra fun hn ↦ h2 ⟨h1, hn⟩, fun hf ↦ ⟨hsub hf, fun h ↦ h.2 hf⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hdiff]; refine hGB_asc.sdiff_of_forall_exists_degree_le fun g hg hgD ↦ ?_
      have hg_not : g ∉ pathGroebnerSet n K := fun hm ↦ hgD.2 hm
      rcases (mem_ascendingTreeGroebnerSet_iff _ K).mp hg with ⟨u, v, P, hP, huv, hcase⟩
      cases P with
      | nil => exact absurd rfl huv.ne
      | @cons _ a _ hadj1 Q =>
        have hua := pathGraph_step_eq_of_isPath hP huv; cases Q with
        | nil =>
          exfalso; refine hg_not ((mem_pathGroebnerSet_iff n K).mpr (Or.inl ⟨u, v, hua, ?_⟩))
          rcases hcase with ⟨_, rfl⟩ | ⟨hev, _⟩
          · simp [gOddPath_def, interiorVertices_cons_nil hadj1]
          · simp at hev
        | @cons _ b _ hadj2 R =>
          have hQ := hP.of_cons
          have hav : a < v := lt_of_le_of_ne (Fin.le_def.mpr (by omega)) fun heq ↦
            (List.nodup_cons.mp hQ.support_nodup).1 (heq ▸ R.end_mem_support)
          have hab := pathGraph_step_eq_of_isPath hQ hav; cases R with
          | nil =>
            exfalso; refine hg_not ((mem_pathGroebnerSet_iff n K).mpr
              (Or.inr ⟨u, a, v, hua, hab, ?_⟩))
            rcases hcase with ⟨hodd, _⟩ | ⟨_, rfl⟩
            · exact absurd (by decide : Even 2) (Nat.not_even_iff_odd.mpr hodd)
            · simp [gEvenPath_def, interiorVertices_cons_cons_nil hadj1 hadj2]; ring
          | @cons _ c _ hadj3 S =>
            have hub : u < b := Fin.lt_def.mpr (by omega)
            have hab_lt : a < b := Fin.lt_def.mpr (by omega)
            have hbv : b < v := lt_of_le_of_ne (Fin.le_def.mpr (by omega)) fun heq ↦
              (List.nodup_cons.mp hQ.of_cons.support_nodup).1 (heq ▸ S.end_mem_support)
            have ha_int : a ∈ interiorVertices (.cons hadj1 (.cons hadj2 (.cons hadj3 S))) :=
              mem_interiorVertices.mpr
                ⟨by simp, (Fin.lt_def.mpr (by omega) : u < a).ne', hav.ne⟩
            have hb_int : b ∈ interiorVertices (.cons hadj1 (.cons hadj2 (.cons hadj3 S))) :=
              mem_interiorVertices.mpr ⟨by simp, hub.ne', hbv.ne⟩
            refine ⟨xVar u * yVar a * yVar b - yVar u * yVar a * xVar b,
              hdiff ▸ (mem_pathGroebnerSet_iff n K).mpr (Or.inr ⟨u, a, b, hua, hab, rfl⟩),
              (degree_triple_skew (K := K) hub).2.1.leadingCoeff_eq_one ▸ isUnit_one, ?_⟩
            rw [(degree_triple_skew hub).1]
            have hle_sum {M : Finset (Fin n)} (haM : a ∈ M) (hbM : b ∈ M) :
                Finsupp.single (Sum.inl u) 1 + Finsupp.single (Sum.inr a) 1 +
                  Finsupp.single (Sum.inr b) 1 ≤
                Finsupp.single (Sum.inl u) 1 + ∑ w ∈ M, Finsupp.single (Sum.inr w) 1 := by
              intro z; rcases z with w | w <;> simp only [Finsupp.add_apply,
                Finsupp.single_apply, reduceCtorEq, ↓reduceIte, add_zero,
                sum_single_apply_eq Sum.inr_injective]
              · split_ifs <;> omega
              · have := hab_lt.ne; split_ifs <;> simp_all
            rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · rw [degree_gOddPath]; exact (hle_sum ha_int hb_int).trans fun _ ↦ by
                simp only [Finsupp.add_apply]; omega
            · rw [degree_gEvenPath _ K huv]; simp only [Finset.sum_empty, add_zero,
                Finset.sdiff_empty]; exact (hle_sum ha_int hb_int).trans fun _ ↦ by
                simp only [Finsupp.add_apply]; omega
    · rintro g hg; rcases (mem_pathGroebnerSet_iff n K).mp hg with
        ⟨i, j, _, rfl⟩ | ⟨i, j, k, hij, hjk, rfl⟩
      · exact lssTwoGen_binomial_ne_zero K i j
      · exact (degree_triple_skew (Fin.lt_def.mpr (by omega) : i < k)).2.2
    · rintro g hg; rcases (mem_pathGroebnerSet_iff n K).mp hg with
        ⟨i, j, _, rfl⟩ | ⟨i, j, k, hij, hjk, rfl⟩
      · exact monic_lssTwoGen_binomial i j
      · exact (degree_triple_skew (Fin.lt_def.mpr (by omega) : i < k)).2.1
    · rintro g hg c hc h hh hne hle; rw [mem_pathGroebnerSet_iff] at hg hh
      rcases hg with ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hjk, rfl⟩ <;>
        rcases hh with ⟨i', j', hij', rfl⟩ | ⟨i', j', k', hij', hjk', rfl⟩
      · obtain ⟨rfl, rfl⟩ := eq_of_deg_bin_le_bin (Fin.lt_def.mpr (by omega))
          (Fin.lt_def.mpr (by omega)) hc hle; exact hne rfl
      · exact not_deg_triple_le_bin (Fin.lt_def.mpr (by omega) : i' < k') hc hle
      · exact not_deg_bin_le_triple (Fin.lt_def.mpr (by omega) : i' < j') hc hle
      · rcases triple_triple_cases (Fin.lt_def.mpr (by omega) : i' < k')
            (Fin.ne_of_lt (Fin.lt_def.mpr (by omega))) hc hle with
          ⟨rfl, ⟨rfl, rfl⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩
        · exact hne rfl
        all_goals exfalso; omega

end Examples

end Papers.arxiv_2305_18587
