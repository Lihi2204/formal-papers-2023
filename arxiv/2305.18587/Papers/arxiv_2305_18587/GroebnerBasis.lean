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

public import PaperLib.RingTheory.Groebner.HomogeneousInitial
public import PaperLib.RingTheory.Groebner.MinimalBasis
public import PaperLib.RingTheory.StanleyReisner.Defs
public import Papers.arxiv_2305_18587.PathSplitting

import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.MonomialOrder

/-!
# Gröbner Basis of LSS Ideals Associated to Trees (Theorems 1.1 and 2.1)

Formalization of Buchberger's criterion (Theorem 1.1, `main.tex:135–137`, recalled from `TauCeti`)
and the S-polynomial reductions and main Gröbner basis / radicality results of Section 2
(`main.tex:157–391`) of arXiv:2305.18587v1, all proved under standard Lean axioms.

## Main declarations

- `buchbergerCriterion`: Theorem 1.1 (`main.tex:135–137`), Buchberger's S-polynomial criterion
  for a generating set `G` of an ideal `I ⊆ MvPolynomial σ K` over a field `K`.
- `sPoly_odd_odd`, `sPoly_odd_even`, `sPoly_even_even_shared`, `sPoly_even_even_tree_4a`:
  S-polynomial zero-remainder reductions for odd and even path polynomials.
- `groebnerBasis_treeGroebnerSet`, `groebnerBasis_treeGroebnerSet_of_labeling`: Theorem 2.1,
  showing `treeGroebnerSet T K` is a Gröbner basis of `lssTwoIdeal T K` under `lssOrder V`.
- `isSquarefreeMonomialIdeal_initialIdeal_lssTwoIdeal`, `isRadical_lssTwoIdeal`,
  `isRadical_lssIdeal_two`: squarefreeness of the initial ideal and radicality of LSS ideals of
  trees.
-/

public section

namespace Papers.arxiv_2305_18587

open scoped MonomialOrder

section Theorem11

/-- **Theorem 1.1 (`main.tex:135–137`, Buchberger's criterion)**: Over a field `K`, a generating
set `G` of an ideal `I ⊆ MvPolynomial σ K` is a Gröbner basis of `I` with respect to a monomial
order `m` if and only if `m.sPolynomial g₁ g₂` reduces to `0` modulo `G` for all distinct
`g₁, g₂ ∈ G`. Recalls `TauCeti`'s
`MonomialOrder.isGroebnerBasis_iff_span_eq_and_isRemainder_sPolynomial_zero`. -/
theorem buchbergerCriterion {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (G : Set (MvPolynomial σ K)) (I : Ideal (MvPolynomial σ K)) (hspan : Ideal.span G = I) :
    m.IsGroebnerBasis G I ↔
      ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → m.IsRemainder (m.sPolynomial g₁ g₂) G 0 := by
  have hunit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g) := fun g _ hg0 ↦
    ((m.leadingCoeff_ne_zero_iff (f := g)).mpr hg0).isUnit
  rw [MonomialOrder.isGroebnerBasis_iff_span_eq_and_isRemainder_sPolynomial_zero hunit]
  refine ⟨fun ⟨_, hS⟩ g₁ hg₁ g₂ hg₂ _ ↦ hS g₁ hg₁ g₂ hg₂, fun hS ↦ ⟨hspan, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩⟩
  rcases eq_or_ne g₁ g₂ with rfl | hne
  · simp
  · exact hS g₁ hg₁ g₂ hg₂ hne

end Theorem11

section Theorem21AndRadicality

private lemma finset_sum_finsupp_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) : (∑ w ∈ s, f w) a = ∑ w ∈ s, f w a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finsupp.add_apply, ih, Finset.sum_insert hx]

private lemma sum_single_apply_eq {V : Type*} [DecidableEq V] {f : V → V ⊕ V}
    (hf : Function.Injective f) (s : Finset V) (a : V) :
    (∑ w ∈ s, Finsupp.single (f w) 1) (f a) = if a ∈ s then 1 else 0 := by
  rw [finset_sum_finsupp_apply]; simp [Finsupp.single_apply, hf.eq_iff, Finset.sum_ite_eq']

private lemma sum_single_inr_apply_inl {V : Type*} (s : Finset V) (a : V) :
    (∑ w ∈ s, Finsupp.single (Sum.inr w : V ⊕ V) 1) (Sum.inl a) = 0 := by
  rw [finset_sum_finsupp_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by simp

private lemma monomial_add_single_mul {V K : Type*} [CommSemiring K] (M₀ : V ⊕ V →₀ ℕ)
    (a : V ⊕ V) (p : MvPolynomial (V ⊕ V) K) :
    MvPolynomial.monomial (M₀ + Finsupp.single a 1) (1 : K) * p =
      MvPolynomial.monomial M₀ 1 * (MvPolynomial.X a * p) := by
  rw [MvPolynomial.X, ← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul]

private lemma comap_inl_single_inl {V : Type*} (v : V) (n : ℕ) :
    (Finsupp.single (Sum.inl v : V ⊕ V) n).comapDomain Sum.inl Sum.inl_injective.injOn =
      Finsupp.single v n := by
  ext a; simp

private lemma comap_inl_single_inr {V : Type*} (v : V) (n : ℕ) :
    (Finsupp.single (Sum.inr v : V ⊕ V) n).comapDomain Sum.inl Sum.inl_injective.injOn = 0 := by
  ext a; simp

private lemma comap_inl_add {V : Type*} (a b : V ⊕ V →₀ ℕ) :
    (a + b).comapDomain Sum.inl Sum.inl_injective.injOn =
      a.comapDomain Sum.inl Sum.inl_injective.injOn +
      b.comapDomain Sum.inl Sum.inl_injective.injOn := by
  ext v; simp

private lemma sPolynomial_eq_of_monic {σ R : Type*} [CommRing R] {m : MonomialOrder σ}
    {g₁ g₂ t₁ t₂ : MvPolynomial σ R} (hlc₁ : m.leadingCoeff g₁ = 1)
    (hlc₂ : m.leadingCoeff g₂ = 1) (hg₁ : g₁ = MvPolynomial.monomial (m.degree g₁) 1 + t₁)
    (hg₂ : g₂ = MvPolynomial.monomial (m.degree g₂) 1 + t₂) :
    m.sPolynomial g₁ g₂ =
      MvPolynomial.monomial (m.degree g₁ ⊔ m.degree g₂ - m.degree g₁) 1 * t₁ -
      MvPolynomial.monomial (m.degree g₁ ⊔ m.degree g₂ - m.degree g₂) 1 * t₂ := by
  have hm (g t : MvPolynomial σ R) (A : σ →₀ ℕ) (hA : m.degree g ≤ A)
      (hg : g = MvPolynomial.monomial (m.degree g) 1 + t) :
      MvPolynomial.monomial (A - m.degree g) 1 * g =
        MvPolynomial.monomial A 1 + MvPolynomial.monomial (A - m.degree g) 1 * t := by
    conv_lhs => rhs; rw [hg]
    rw [mul_add, MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le hA]
  rw [MonomialOrder.sPolynomial_def, hlc₁, hlc₂,
    hm g₁ t₁ (m.degree g₁ ⊔ m.degree g₂) le_sup_left hg₁,
    hm g₂ t₂ (m.degree g₁ ⊔ m.degree g₂) le_sup_right hg₂]; ring

private lemma tsub_add_add_cancel {σ : Type*} {L A M : σ →₀ ℕ} (h : A + M ≤ L) :
    L - (A + M) + M = L - A := by
  ext z; have := h z; simp only [Finsupp.tsub_apply, Finsupp.add_apply] at this ⊢; omega

private lemma tsub_triple {σ : Type*} (L : σ →₀ ℕ) (a b c : σ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : 1 ≤ L a) (hb : 1 ≤ L b) :
    L - (Finsupp.single a 1 + Finsupp.single c 1) =
      (L - (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1)) +
        Finsupp.single b 1 ∧
    L - (Finsupp.single b 1 + Finsupp.single c 1) =
      (L - (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1)) +
        Finsupp.single a 1 := by
  classical
  constructor <;> ext z <;>
    simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] <;>
    split_ifs <;> simp_all

private lemma tsub_quad {σ : Type*} (L : σ →₀ ℕ) (a b c d : σ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : 1 ≤ L a) (hb : 1 ≤ L b) (hc : 1 ≤ L c) (hd : 1 ≤ L d) :
    L - (Finsupp.single a 1 + Finsupp.single b 1) =
      (L - (Finsupp.single a 1 + Finsupp.single b 1 +
        (Finsupp.single c 1 + Finsupp.single d 1))) + Finsupp.single c 1 + Finsupp.single d 1 ∧
    L - (Finsupp.single c 1 + Finsupp.single d 1) =
      (L - (Finsupp.single a 1 + Finsupp.single b 1 +
        (Finsupp.single c 1 + Finsupp.single d 1))) + Finsupp.single a 1 +
        Finsupp.single b 1 := by
  classical
  constructor <;> ext z <;>
    simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] <;>
    split_ifs <;> simp_all

private lemma sPoly_odd_term_mul {V : Type*} {T : SimpleGraph V} {K : Type*} [CommRing K]
    [Nontrivial K] [LinearOrder V] [WellFoundedGT V] {u v : V} (P : T.Walk u v)
    (L : V ⊕ V →₀ ℕ) (hL : (lssOrder V).degree (gOddPath T K P) ≤ L) :
    let M : V ⊕ V →₀ ℕ := ∑ w ∈ interiorVertices P, Finsupp.single (Sum.inr w) 1
    gOddPath T K P = MvPolynomial.monomial ((lssOrder V).degree (gOddPath T K P)) 1 +
      MvPolynomial.monomial M 1 * (yVar u * yVar v) ∧
    MvPolynomial.monomial (L - (lssOrder V).degree (gOddPath T K P)) (1 : K) *
      (MvPolynomial.monomial M 1 * (yVar u * yVar v)) =
      MvPolynomial.monomial (L - (Finsupp.single (Sum.inl u) 1 + Finsupp.single (Sum.inl v) 1))
        (1 : K) * (yVar u * yVar v) := by
  intro M; constructor
  · conv_rhs => rw [degree_gOddPath]
    rw [gOddPath_eq_monomial_mul, mul_add, show (xVar u * xVar v : MvPolynomial (V ⊕ V) K) =
        MvPolynomial.monomial (Finsupp.single (Sum.inl u) 1 + Finsupp.single (Sum.inl v) 1) 1 by
      simp [xVar_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial],
      MvPolynomial.monomial_mul_monomial, one_mul, add_comm M]
  · rw [← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul, degree_gOddPath]
    rw [degree_gOddPath] at hL; rw [tsub_add_add_cancel hL]

private lemma sPoly_even_term_mul {V : Type*} {T : SimpleGraph V} {K : Type*} [CommRing K]
    [Nontrivial K] [LinearOrder V] [WellFoundedGT V] {u v : V} (huv : u < v)
    (P : T.Walk u v) (O : Finset V) (L : V ⊕ V →₀ ℕ)
    (hL : (lssOrder V).degree (gEvenPath T K P O) ≤ L) :
    let M : V ⊕ V →₀ ℕ := (∑ w ∈ O, Finsupp.single (Sum.inl w) 1) +
      ∑ w ∈ interiorVertices P \ O, Finsupp.single (Sum.inr w) 1
    gEvenPath T K P O = MvPolynomial.monomial ((lssOrder V).degree (gEvenPath T K P O)) 1 +
      -(MvPolynomial.monomial M (1 : K) * (xVar v * yVar u)) ∧
    MvPolynomial.monomial (L - (lssOrder V).degree (gEvenPath T K P O)) (1 : K) *
      -(MvPolynomial.monomial M (1 : K) * (xVar v * yVar u)) =
      -(MvPolynomial.monomial (L - (Finsupp.single (Sum.inl u) 1 + Finsupp.single (Sum.inr v) 1))
        (1 : K) * (xVar v * yVar u)) := by
  intro M; constructor
  · conv_rhs => rw [degree_gEvenPath T K huv]
    rw [gEvenPath_eq_monomial_mul, mul_sub, show (xVar u * yVar v : MvPolynomial (V ⊕ V) K) =
        MvPolynomial.monomial (Finsupp.single (Sum.inl u) 1 + Finsupp.single (Sum.inr v) 1) 1 by
      simp [xVar_apply, yVar_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial],
      MvPolynomial.monomial_mul_monomial, one_mul, ← sub_eq_add_neg]; congr 2; abel_nf
  · rw [mul_neg, ← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul, degree_gEvenPath T K huv]
    rw [degree_gEvenPath T K huv, add_assoc] at hL; rw [add_assoc, tsub_add_add_cancel hL]

private lemma sPoly_odd_odd_eq {V : Type*} {T : SimpleGraph V} {K : Type*} [CommRing K]
    [Nontrivial K] [LinearOrder V] [WellFoundedGT V] {u₁ u₂ v₁ v₂ : V} (P : T.Walk u₁ u₂)
    (Q : T.Walk v₁ v₂) :
    let L := (lssOrder V).degree (gOddPath T K P) ⊔ (lssOrder V).degree (gOddPath T K Q)
    (lssOrder V).sPolynomial (gOddPath T K P) (gOddPath T K Q) =
      MvPolynomial.monomial (L - (Finsupp.single (Sum.inl u₁) 1 + Finsupp.single (Sum.inl u₂) 1))
        1 * (yVar u₁ * yVar u₂) -
      MvPolynomial.monomial (L - (Finsupp.single (Sum.inl v₁) 1 + Finsupp.single (Sum.inl v₂) 1))
        1 * (yVar v₁ * yVar v₂) := by
  intro L; have h1 := sPoly_odd_term_mul (K := K) P L le_sup_left
  have h2 := sPoly_odd_term_mul (K := K) Q L le_sup_right
  rw [sPolynomial_eq_of_monic (leadingCoeff_gOddPath T K P) (leadingCoeff_gOddPath T K Q)
    h1.1 h2.1, h1.2, h2.2]

private lemma sPoly_odd_even_eq {V : Type*} {T : SimpleGraph V} {K : Type*} [CommRing K]
    [Nontrivial K] [LinearOrder V] [WellFoundedGT V] {u₁ u₂ v₁ v₂ : V} (hv : v₁ < v₂)
    (P : T.Walk u₁ u₂) (Q : T.Walk v₁ v₂) (O : Finset V) :
    let L := (lssOrder V).degree (gOddPath T K P) ⊔ (lssOrder V).degree (gEvenPath T K Q O)
    (lssOrder V).sPolynomial (gOddPath T K P) (gEvenPath T K Q O) =
      MvPolynomial.monomial (L - (Finsupp.single (Sum.inl u₁) 1 + Finsupp.single (Sum.inl u₂) 1))
        1 * (yVar u₁ * yVar u₂) +
      MvPolynomial.monomial (L - (Finsupp.single (Sum.inl v₁) 1 + Finsupp.single (Sum.inr v₂) 1))
        1 * (xVar v₂ * yVar v₁) := by
  intro L; have h1 := sPoly_odd_term_mul (K := K) P L le_sup_left
  have h2 := sPoly_even_term_mul (K := K) hv Q O L le_sup_right
  rw [sPolynomial_eq_of_monic (leadingCoeff_gOddPath T K P)
    (leadingCoeff_gEvenPath T K hv Q O) h1.1 h2.1, h1.2, h2.2, sub_neg_eq_add]

private lemma sPoly_even_even_eq {V : Type*} {T : SimpleGraph V} {K : Type*} [CommRing K]
    [Nontrivial K] [LinearOrder V] [WellFoundedGT V] {u₁ u₂ v₁ v₂ : V} (hu : u₁ < u₂)
    (hv : v₁ < v₂) (P : T.Walk u₁ u₂) (Q : T.Walk v₁ v₂) (O_P O_Q : Finset V) :
    let L := (lssOrder V).degree (gEvenPath T K P O_P) ⊔ (lssOrder V).degree (gEvenPath T K Q O_Q)
    (lssOrder V).sPolynomial (gEvenPath T K P O_P) (gEvenPath T K Q O_Q) =
      MvPolynomial.monomial (L - (Finsupp.single (Sum.inl v₁) 1 + Finsupp.single (Sum.inr v₂) 1))
        1 * (xVar v₂ * yVar v₁) -
      MvPolynomial.monomial (L - (Finsupp.single (Sum.inl u₁) 1 + Finsupp.single (Sum.inr u₂) 1))
        1 * (xVar u₂ * yVar u₁) := by
  intro L; have h1 := sPoly_even_term_mul (K := K) hu P O_P L le_sup_left
  have h2 := sPoly_even_term_mul (K := K) hv Q O_Q L le_sup_right
  rw [sPolynomial_eq_of_monic (leadingCoeff_gEvenPath T K hu P O_P)
    (leadingCoeff_gEvenPath T K hv Q O_Q) h1.1 h2.1, h1.2, h2.2, neg_sub_neg]

private lemma one_le_deg_odd_of_supp {V : Type*} {T : SimpleGraph V} {K : Type*} [CommRing K]
    [Nontrivial K] [LinearOrder V] [WellFoundedGT V] {u v w : V} {P : T.Walk u v}
    (hw : w ∈ P.support) :
    (1 ≤ (lssOrder V).degree (gOddPath T K P) (Sum.inl w) ∨
      1 ≤ (lssOrder V).degree (gOddPath T K P) (Sum.inr w)) ∧
    (w ≠ u → w ≠ v → 1 ≤ (lssOrder V).degree (gOddPath T K P) (Sum.inr w)) := by
  rw [degree_gOddPath]; refine ⟨?_, fun hwu hwv ↦ ?_⟩
  · by_cases hwu : w = u; · subst hwu; left; simp
    · by_cases hwv : w = v; · subst hwv; left; simp
      · right; rw [Finsupp.add_apply, Finsupp.add_apply, sum_single_apply_eq Sum.inr_injective]
        simp [mem_interiorVertices.mpr ⟨hw, hwu, hwv⟩]
  · rw [Finsupp.add_apply, Finsupp.add_apply, sum_single_apply_eq Sum.inr_injective]
    simp [mem_interiorVertices.mpr ⟨hw, hwu, hwv⟩]

private lemma one_le_deg_even_of_supp {V : Type*} {T : SimpleGraph V} {K : Type*} [CommRing K]
    [Nontrivial K] [LinearOrder V] [WellFoundedGT V] {u v w : V} (huv : u < v)
    {P : T.Walk u v} (O : Finset V) (hw : w ∈ P.support) :
    (1 ≤ (lssOrder V).degree (gEvenPath T K P O) (Sum.inl w) ∨
      1 ≤ (lssOrder V).degree (gEvenPath T K P O) (Sum.inr w)) ∧
    (w ≠ u → w ∉ O → 1 ≤ (lssOrder V).degree (gEvenPath T K P O) (Sum.inr w)) := by
  rw [degree_gEvenPath T K huv]; refine ⟨?_, fun hwu hwO ↦ ?_⟩
  · by_cases hwu : w = u; · subst hwu; left; simp
    · by_cases hwv : w = v; · subst hwv; right; simp
      · by_cases hwO : w ∈ O
        · left; rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
            sum_single_apply_eq Sum.inl_injective]; simp [hwO]
        · right; rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
            sum_single_apply_eq Sum.inr_injective]
          simp [mem_interiorVertices.mpr ⟨hw, hwu, hwv⟩, hwO]
  · by_cases hwv : w = v; · subst hwv; simp
    · rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
        sum_single_apply_eq Sum.inr_injective]
      simp [mem_interiorVertices.mpr ⟨hw, hwu, hwv⟩, hwO]

private lemma mem_supp_of_deg_odd {V : Type*} {T : SimpleGraph V} {K : Type*} [CommRing K]
    [Nontrivial K] [LinearOrder V] [WellFoundedGT V] {u v : V} {P : T.Walk u v} (z : V ⊕ V)
    (hz : z ∈ ((lssOrder V).degree (gOddPath T K P)).support) : Sum.elim id id z ∈ P.support := by
  rw [Finsupp.mem_support_iff, degree_gOddPath] at hz
  rcases z with w | w <;> by_contra hnw <;> apply hz
  · simp [show w ≠ u from fun h ↦ hnw (h ▸ P.start_mem_support),
      show w ≠ v from fun h ↦ hnw (h ▸ P.end_mem_support)]
  · simp [Finsupp.single_apply, Finset.sum_ite_eq',
      show w ∉ interiorVertices P from fun h ↦ hnw (mem_interiorVertices.mp h).1]

private lemma mem_supp_of_deg_even {V : Type*} {T : SimpleGraph V} {K : Type*} [CommRing K]
    [Nontrivial K] [LinearOrder V] [WellFoundedGT V] {u v : V} (huv : u < v)
    {P : T.Walk u v} {O : Finset V} (hO : O ⊆ interiorVertices P) (z : V ⊕ V)
    (hz : z ∈ ((lssOrder V).degree (gEvenPath T K P O)).support) :
    Sum.elim id id z ∈ P.support := by
  rw [Finsupp.mem_support_iff, degree_gEvenPath T K huv] at hz
  rcases z with w | w <;> by_contra hnw <;> apply hz
  · simp [Finsupp.single_apply, Finset.sum_ite_eq',
      show u ≠ w from fun h ↦ hnw (h ▸ P.start_mem_support),
      show w ∉ O from fun h ↦ hnw (mem_interiorVertices.mp (hO h)).1]
  · simp [Finsupp.single_apply, Finset.sum_ite_eq',
      show v ≠ w from fun h ↦ hnw (h ▸ P.end_mem_support),
      show w ∉ interiorVertices P from fun h ↦ hnw (mem_interiorVertices.mp h).1]

private lemma exists_shared_mem_support {V K : Type*} [CommSemiring K] {T : SimpleGraph V}
    [LinearOrder V] [WellFoundedGT V] {u₁ u₂ v₁ v₂ : V} {P : T.Walk u₁ u₂} {Q : T.Walk v₁ v₂}
    {g₁ g₂ : MvPolynomial (V ⊕ V) K}
    (hp : ∀ z ∈ ((lssOrder V).degree g₁).support, Sum.elim id id z ∈ P.support)
    (hq : ∀ z ∈ ((lssOrder V).degree g₂).support, Sum.elim id id z ∈ Q.support)
    (hnd : ¬ Disjoint ((lssOrder V).degree g₁).support ((lssOrder V).degree g₂).support) :
    ∃ z, z ∈ P.support ∧ z ∈ Q.support := by
  rw [Finset.not_disjoint_iff] at hnd; obtain ⟨z, h1, h2⟩ := hnd
  exact ⟨Sum.elim id id z, hp z h1, hq z h2⟩

private lemma hasVar_sub_add {V : Type*} {L A B : V ⊕ V →₀ ℕ} {w : V}
    (hL : 1 ≤ L (Sum.inl w) ∨ 1 ≤ L (Sum.inr w))
    (hAx : A (Sum.inl w) = 0 ∨ 1 ≤ B (Sum.inl w) ∨ 1 ≤ B (Sum.inr w))
    (hAy : A (Sum.inr w) = 0 ∨ 1 ≤ B (Sum.inl w) ∨ 1 ≤ B (Sum.inr w)) :
    1 ≤ (L - A + B) (Sum.inl w) ∨ 1 ≤ (L - A + B) (Sum.inr w) := by
  simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega

private lemma hasY_sub_add {V : Type*} {L A B : V ⊕ V →₀ ℕ} {w : V}
    (hL : 1 ≤ L (Sum.inr w) ∨ 1 ≤ B (Sum.inr w)) (hAy : A (Sum.inr w) = 0 ∨ 1 ≤ B (Sum.inr w)) :
    1 ≤ (L - A + B) (Sum.inr w) := by
  simp only [Finsupp.add_apply, Finsupp.tsub_apply]; omega

private lemma one_le_sup_of_union {V : Type*} {d₁ d₂ : V ⊕ V →₀ ℕ} {P₁ P₂ : Prop} {w : V}
    (hw : P₁ ∨ P₂) (h₁ : P₁ → 1 ≤ d₁ (Sum.inl w) ∨ 1 ≤ d₁ (Sum.inr w))
    (h₂ : P₂ → 1 ≤ d₂ (Sum.inl w) ∨ 1 ≤ d₂ (Sum.inr w)) :
    1 ≤ (d₁ ⊔ d₂) (Sum.inl w) ∨ 1 ≤ (d₁ ⊔ d₂) (Sum.inr w) :=
  hw.elim (fun h ↦ (h₁ h).imp (le_trans · ((le_sup_left : d₁ ≤ d₁ ⊔ d₂) _))
      (le_trans · ((le_sup_left : d₁ ≤ d₁ ⊔ d₂) _)))
    (fun h ↦ (h₂ h).imp (le_trans · ((le_sup_right : d₂ ≤ d₁ ⊔ d₂) _))
      (le_trans · ((le_sup_right : d₂ ≤ d₁ ⊔ d₂) _)))

private lemma one_le_sup_even_even {V : Type*} {T : SimpleGraph V} {K : Type*} [CommRing K]
    [Nontrivial K] [LinearOrder V] [WellFoundedGT V] {u₁ u₂ v₁ v₂ w : V} (hu : u₁ < u₂)
    (hv : v₁ < v₂) {P : T.Walk u₁ u₂} {Q : T.Walk v₁ v₂} (O_P O_Q : Finset V)
    (hw : w ∈ P.support ∨ w ∈ Q.support) :
    let L := (lssOrder V).degree (gEvenPath T K P O_P) ⊔
      (lssOrder V).degree (gEvenPath T K Q O_Q)
    1 ≤ L (Sum.inl w) ∨ 1 ≤ L (Sum.inr w) :=
  one_le_sup_of_union hw (fun h ↦ (one_le_deg_even_of_supp hu O_P h).1)
    (fun h ↦ (one_le_deg_even_of_supp hv O_Q h).1)

private lemma one_le_sup_even_even_y {V : Type*} {T : SimpleGraph V} {K : Type*} [CommRing K]
    [Nontrivial K] [LinearOrder V] [WellFoundedGT V] {u₁ u₂ v₁ v₂ w : V} (hu : u₁ < u₂)
    (hv : v₁ < v₂) {P : T.Walk u₁ u₂} {Q : T.Walk v₁ v₂}
    (hw : w ∈ P.support ∨ w ∈ Q.support) (hwu : w ≠ u₁) (hwv : w ≠ v₁) :
    1 ≤ ((lssOrder V).degree (gEvenPath T K P ∅) ⊔
      (lssOrder V).degree (gEvenPath T K Q ∅)) (Sum.inr w) :=
  hw.elim (fun h ↦ le_trans ((one_le_deg_even_of_supp hu ∅ h).2 hwu (by simp))
      ((le_sup_left : (lssOrder V).degree (gEvenPath T K P ∅) ≤ _) _))
    (fun h ↦ le_trans ((one_le_deg_even_of_supp hv ∅ h).2 hwv (by simp))
      ((le_sup_right : (lssOrder V).degree (gEvenPath T K Q ∅) ≤ _) _))

private lemma sPoly_odd_odd_shared {V : Type*} {T : SimpleGraph V} {K : Type*} [Field K]
    [LinearOrder V] [WellFoundedGT V] (hT : T.IsTree) {G : Set (MvPolynomial (V ⊕ V) K)}
    (hG_even : ∀ {a b : V} (R : T.Walk a b), R.IsPath → a < b → Even R.length →
      gEvenPath T K R ∅ ∈ G)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {P : T.Walk a c} {Q : T.Walk b c}
    (hP : P.IsPath) (hQ : Q.IsPath) (hPodd : Odd P.length) (hQodd : Odd Q.length)
    (hnd : ¬ Disjoint ((lssOrder V).degree (gOddPath T K P)).support
      ((lssOrder V).degree (gOddPath T K Q)).support) :
    (lssOrder V).IsRemainder
      ((lssOrder V).sPolynomial (gOddPath T K P) (gOddPath T K Q)) G 0 := by
  let L := (lssOrder V).degree (gOddPath T K P) ⊔ (lssOrder V).degree (gOddPath T K Q)
  obtain ⟨hL1, hL2⟩ := tsub_triple L (Sum.inl a) (Sum.inl b) (Sum.inl c)
    (by simp [hab]) (by simp [hac]) (by simp [hbc])
    ((le_sup_left : _ ≤ L) (Sum.inl a) |>.trans' (by rw [degree_gOddPath]; simp))
    ((le_sup_right : _ ≤ L) (Sum.inl b) |>.trans' (by rw [degree_gOddPath]; simp))
  let L₀ := L - (Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inl b) 1 +
    Finsupp.single (Sum.inl c) 1)
  rw [sPoly_odd_odd_eq, hL1, hL2, show MvPolynomial.monomial (L₀ + Finsupp.single (Sum.inl b) 1)
      (1 : K) * (yVar a * yVar c) - MvPolynomial.monomial (L₀ + Finsupp.single (Sum.inl a) 1) 1 *
        (yVar b * yVar c) = -(MvPolynomial.monomial (L₀ + Finsupp.single (Sum.inr c) 1) 1 *
          (xVar a * yVar b - xVar b * yVar a)) by
    simp only [monomial_add_single_mul, xVar_apply, yVar_apply]; ring]
  obtain ⟨z, hzP, hzQ⟩ := exists_shared_mem_support mem_supp_of_deg_odd mem_supp_of_deg_odd hnd
  obtain ⟨R, hR, hRsup⟩ := exists_path_support_subset_union P Q hzP hzQ P.start_mem_support
    Q.start_mem_support
  have hRev : Even R.length := (even_length_iff_coloringTwo_eq hT R).mpr <| by
    have hca := (odd_length_iff_coloringTwo_ne hT P).mp hPodd
    have hcb := (odd_length_iff_coloringTwo_ne hT Q).mp hQodd
    have := (hT.coloringTwo a).isLt; have := (hT.coloringTwo b).isLt
    have := (hT.coloringTwo c).isLt
    exact Fin.ext (by simp only [ne_eq, Fin.ext_iff] at hca hcb; omega)
  refine (isRemainder_evenBinomial_of_y hG_even R hR hab hRev fun w hw ↦ ?_).zero_neg
  have ⟨hwR, hwa, hwb⟩ := mem_interiorVertices.mp hw; dsimp only [L₀]
  refine hasY_sub_add ((em (w = c)).symm.imp (fun hwc ↦ (hRsup w hwR).elim
    (fun h ↦ le_trans ((one_le_deg_odd_of_supp h).2 hwa hwc) ((le_sup_left : _ ≤ L) _))
    (fun h ↦ le_trans ((one_le_deg_odd_of_supp h).2 hwb hwc) ((le_sup_right : _ ≤ L) _)))
    (by rintro rfl; simp)) (Or.inl (by simp [Finsupp.add_apply]))

/-- Zero-remainder S-polynomial reduction for two odd-length path polynomials in a tree. -/
theorem sPoly_odd_odd {V : Type*} {T : SimpleGraph V} {K : Type*} [Field K]
    [LinearOrder V] [WellFoundedGT V] (hT : T.IsTree) {G : Set (MvPolynomial (V ⊕ V) K)}
    (hG_odd : ∀ {a b : V} (R : T.Walk a b), R.IsPath → a < b → Odd R.length → gOddPath T K R ∈ G)
    (hG_even : ∀ {a b : V} (R : T.Walk a b), R.IsPath → a < b → Even R.length →
      gEvenPath T K R ∅ ∈ G)
    {u₁ u₂ v₁ v₂ : V} {P : T.Walk u₁ u₂} {Q : T.Walk v₁ v₂} (hP : P.IsPath) (hQ : Q.IsPath)
    (hu : u₁ < u₂) (hv : v₁ < v₂) (hPodd : Odd P.length) (hQodd : Odd Q.length)
    (hne : gOddPath T K P ≠ gOddPath T K Q)
    (hnd : ¬ Disjoint ((lssOrder V).degree (gOddPath T K P)).support
      ((lssOrder V).degree (gOddPath T K Q)).support) :
    (lssOrder V).IsRemainder
      ((lssOrder V).sPolynomial (gOddPath T K P) (gOddPath T K Q)) G 0 := by
  have hu₁₂ := ne_of_lt hu; have hv₁₂ := ne_of_lt hv
  by_cases h11 : u₁ = v₁
  · subst h11; by_cases h22 : u₂ = v₂
    · subst h22; exact absurd (congrArg (gOddPath T K)
        (congrArg Subtype.val ((hT.isAcyclic.subsingleton_path u₁ u₂).elim ⟨P, hP⟩ ⟨Q, hQ⟩))) hne
    · rw [← gOddPath_reverse T K P, ← gOddPath_reverse T K Q] at hnd ⊢
      exact sPoly_odd_odd_shared hT hG_even h22 hu₁₂.symm hv₁₂.symm hP.reverse hQ.reverse
        (by simpa using hPodd) (by simpa using hQodd) hnd
  · by_cases h12 : u₁ = v₂
    · subst h12; rw [← gOddPath_reverse T K P] at hnd ⊢
      exact sPoly_odd_odd_shared hT hG_even (ne_of_gt (lt_trans hv hu)) hu₁₂.symm hv₁₂
        hP.reverse hQ (by simpa using hPodd) hQodd hnd
    · by_cases h21 : u₂ = v₁
      · subst h21; rw [← gOddPath_reverse T K Q] at hnd ⊢
        exact sPoly_odd_odd_shared hT hG_even (ne_of_lt (lt_trans hu hv)) hu₁₂ hv₁₂.symm
          hP hQ.reverse hPodd (by simpa using hQodd) hnd
      · by_cases h22 : u₂ = v₂
        · subst h22; exact sPoly_odd_odd_shared hT hG_even h11 hu₁₂ hv₁₂ hP hQ hPodd hQodd hnd
        · let M₁ : V ⊕ V →₀ ℕ := ∑ w ∈ interiorVertices P, Finsupp.single (Sum.inr w) 1
          let M₂ : V ⊕ V →₀ ℕ := ∑ w ∈ interiorVertices Q, Finsupp.single (Sum.inr w) 1
          let Y := M₁ ⊔ M₂
          have hL1 : (lssOrder V).degree (gOddPath T K P) ⊔ (lssOrder V).degree (gOddPath T K Q) -
              (Finsupp.single (Sum.inl u₁) 1 + Finsupp.single (Sum.inl u₂) 1) =
              Finsupp.single (Sum.inl v₁) 1 + Finsupp.single (Sum.inl v₂) 1 + Y := by
            ext z; rcases z with w | w <;>
              simp only [Finsupp.tsub_apply, Finsupp.sup_apply, degree_gOddPath, Finsupp.add_apply,
                sum_single_inr_apply_inl, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
                sum_single_apply_eq Sum.inr_injective, add_zero, zero_add, Y, M₁, M₂] <;>
              split_ifs <;> simp_all
          have hL2 : (lssOrder V).degree (gOddPath T K P) ⊔ (lssOrder V).degree (gOddPath T K Q) -
              (Finsupp.single (Sum.inl v₁) 1 + Finsupp.single (Sum.inl v₂) 1) =
              Finsupp.single (Sum.inl u₁) 1 + Finsupp.single (Sum.inl u₂) 1 + Y := by
            ext z; rcases z with w | w <;>
              simp only [Finsupp.tsub_apply, Finsupp.sup_apply, degree_gOddPath, Finsupp.add_apply,
                sum_single_inr_apply_inl, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
                sum_single_apply_eq Sum.inr_injective, add_zero, zero_add, Y, M₁, M₂] <;>
              split_ifs <;> simp_all
          let f₁ := MvPolynomial.monomial (Y - M₂ + Finsupp.single (Sum.inr u₁) 1 +
            Finsupp.single (Sum.inr u₂) 1) (1 : K) * gOddPath T K Q
          let f₂ := MvPolynomial.monomial (Y - M₁ + Finsupp.single (Sum.inr v₁) 1 +
            Finsupp.single (Sum.inr v₂) 1) (1 : K) * gOddPath T K P
          have hseq : (lssOrder V).sPolynomial (gOddPath T K P) (gOddPath T K Q) = f₁ - f₂ := by
            have hf (A : V ⊕ V →₀ ℕ) (hA : A ≤ Y) (x y : V) :
                Y - A + Finsupp.single (Sum.inr x) 1 + Finsupp.single (Sum.inr y) 1 + A =
                  Y + Finsupp.single (Sum.inr x) 1 + Finsupp.single (Sum.inr y) 1 := by
              ext z; have := hA z
              simp only [Finsupp.add_apply, Finsupp.tsub_apply] at this ⊢; omega
            rw [sPoly_odd_odd_eq, hL1, hL2]; dsimp only [f₁, f₂]
            rw [gOddPath_eq_monomial_mul T K Q, gOddPath_eq_monomial_mul T K P]
            conv_rhs => lhs; rw [← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul]
            conv_rhs => rhs; rw [← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul]
            rw [hf M₂ le_sup_right, hf M₁ le_sup_left]
            conv_lhs => simp only [add_comm _ Y, ← add_assoc]
            simp only [monomial_add_single_mul, xVar_apply, yVar_apply]
            ring
          have hf₁_ne : f₁ ≠ 0 := mul_ne_zero (by simp) (gOddPath_ne_zero T K Q)
          have hf₂_ne : f₂ ≠ 0 := mul_ne_zero (by simp) (gOddPath_ne_zero T K P)
          have hdeg_ne : (lssOrder V).degree f₁ ≠ (lssOrder V).degree f₂ := fun heq ↦ by
            have h1 := congrArg (fun d : V ⊕ V →₀ ℕ ↦ d (Sum.inl v₁)) heq
            dsimp only [f₁, f₂] at h1
            rw [lssOrder_degree_monomial_mul_of_ne_zero _ (gOddPath_ne_zero T K Q),
              lssOrder_degree_monomial_mul_of_ne_zero _ (gOddPath_ne_zero T K P),
              degree_gOddPath, degree_gOddPath] at h1
            simp [Y, M₁, M₂, Finsupp.single_apply, sum_single_inr_apply_inl, h11, h21] at h1
          rw [hseq]
          exact isRemainder_zero_sub (MonomialOrder.IsRemainder.zero_of_monomial_mul_mem
              (hG_odd Q hQ hv hQodd) _ (fun _ ↦ Submonoid.one_mem _))
            (MonomialOrder.IsRemainder.zero_of_monomial_mul_mem (hG_odd P hP hu hPodd) _
              (fun _ ↦ Submonoid.one_mem _))
            fun _ ↦ (degree_sub_bounds_of_ne hf₁_ne hf₂_ne hdeg_ne).2

private lemma sPoly_odd_even_shared {V : Type*} {T : SimpleGraph V} {K : Type*} [Field K]
    [LinearOrder V] [WellFoundedGT V] (hT : T.IsTree) {G : Set (MvPolynomial (V ⊕ V) K)}
    (hG_odd : ∀ {a b : V} (R : T.Walk a b), R.IsPath → a < b → Odd R.length → gOddPath T K R ∈ G)
    {a c b : V} (hac : a ≠ c) (hcb : c < b) {P : T.Walk a c} {Q : T.Walk c b} {O : Finset V}
    (hP : P.IsPath) (hQ : Q.IsPath) (hPodd : Odd P.length) (hQev : Even Q.length)
    (hO : IsOddSubset Q O) (hG_O : O = ∅ ∨ treeGroebnerSet T K ⊆ G)
    (hnd : ¬ Disjoint ((lssOrder V).degree (gOddPath T K P)).support
      ((lssOrder V).degree (gEvenPath T K Q O)).support) :
    (lssOrder V).IsRemainder
      ((lssOrder V).sPolynomial (gOddPath T K P) (gEvenPath T K Q O)) G 0 := by
  have hab : a ≠ b := fun h ↦ (odd_length_iff_coloringTwo_ne hT P).mp hPodd
    (h ▸ ((even_length_iff_coloringTwo_eq hT Q).mp hQev).symm)
  let L := (lssOrder V).degree (gOddPath T K P) ⊔ (lssOrder V).degree (gEvenPath T K Q O)
  obtain ⟨hL1, hL2⟩ := tsub_triple L (Sum.inl a) (Sum.inr b) (Sum.inl c) (by simp) (by simp [hac])
    (by simp) ((le_sup_left : _ ≤ L) (Sum.inl a) |>.trans' (by rw [degree_gOddPath]; simp))
    ((le_sup_right : _ ≤ L) (Sum.inr b) |>.trans' (by rw [degree_gEvenPath T K hcb]; simp))
  let L₀ := L - (Finsupp.single (Sum.inl a) 1 + Finsupp.single (Sum.inr b) 1 +
    Finsupp.single (Sum.inl c) 1)
  rw [sPoly_odd_even_eq hcb, hL1, add_comm (Finsupp.single (Sum.inl c) 1), hL2,
    show MvPolynomial.monomial (L₀ + Finsupp.single (Sum.inr b) 1) (1 : K) * (yVar a * yVar c) +
      MvPolynomial.monomial (L₀ + Finsupp.single (Sum.inl a) 1) 1 * (xVar b * yVar c) =
      MvPolynomial.monomial (L₀ + Finsupp.single (Sum.inr c) 1) 1 *
        (xVar a * xVar b + yVar a * yVar b) by
    simp only [monomial_add_single_mul, xVar_apply, yVar_apply]; ring]
  obtain ⟨z, hzP, hzQ⟩ := exists_shared_mem_support mem_supp_of_deg_odd
    (mem_supp_of_deg_even hcb (hO.subset_interiorVertices hQ)) hnd
  obtain ⟨R, hR, hRsup⟩ := exists_path_support_subset_union P Q hzP hzQ P.start_mem_support
    Q.end_mem_support
  have hRodd : Odd R.length := (odd_length_iff_coloringTwo_ne hT R).mpr fun heq ↦
    (odd_length_iff_coloringTwo_ne hT P).mp hPodd
      (heq.trans ((even_length_iff_coloringTwo_eq hT Q).mp hQev).symm)
  have hL_empty : O = ∅ →
      L = (lssOrder V).degree (gOddPath T K P) ⊔ (lssOrder V).degree (gEvenPath T K Q ∅) :=
    fun h ↦ by dsimp only [L]; rw [h]
  refine rem_odd_of_mode hG_odd R hR hab hRodd _ (hG_O.imp (fun hO0 w hw ↦ ?_) fun hsub ↦
    ⟨hsub, fun w hw ↦ ?_⟩)
  · have ⟨hwR, hwa, hwb⟩ := mem_interiorVertices.mp hw
    dsimp only [L₀]; rw [hL_empty hO0]
    refine hasY_sub_add ((em (w = c)).symm.imp (fun hwc ↦ (hRsup w hwR).elim
      (fun h ↦ le_trans ((one_le_deg_odd_of_supp h).2 hwa hwc)
        ((le_sup_left : _ ≤ (_ : V ⊕ V →₀ ℕ)) _))
      (fun h ↦ le_trans ((one_le_deg_even_of_supp hcb ∅ h).2 hwc (by simp))
        ((le_sup_right : _ ≤ (_ : V ⊕ V →₀ ℕ)) _))) (by rintro rfl; simp))
      (Or.inl (by simp [hwb]))
  · have ⟨hwR, hwa, hwb⟩ := mem_interiorVertices.mp hw
    have hL := one_le_sup_of_union (hRsup w hwR) (fun h ↦ (one_le_deg_odd_of_supp (K := K) h).1)
      (fun h ↦ (one_le_deg_even_of_supp (K := K) hcb O h).1)
    by_cases hwc : w = c
    · subst hwc; right; simp [Finsupp.add_apply]
    · exact hasVar_sub_add hL (Or.inl (by simp [hwa, hwc])) (Or.inl (by simp [hwb]))

private lemma xSum_add {V : Type*} (a b : V ⊕ V →₀ ℕ) :
    ((a + b).comapDomain Sum.inl Sum.inl_injective.injOn).sum (fun _ k ↦ k) =
      (a.comapDomain Sum.inl Sum.inl_injective.injOn).sum (fun _ k ↦ k) +
      (b.comapDomain Sum.inl Sum.inl_injective.injOn).sum (fun _ k ↦ k) := by
  rw [comap_inl_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]

/-- Zero-remainder S-polynomial reduction for an odd-length path polynomial and an even-length
path polynomial in a tree. -/
theorem sPoly_odd_even {V : Type*} {T : SimpleGraph V} {K : Type*} [Field K]
    [LinearOrder V] [WellFoundedGT V] (hT : T.IsTree) {G : Set (MvPolynomial (V ⊕ V) K)}
    (hG_odd : ∀ {a b : V} (R : T.Walk a b), R.IsPath → a < b → Odd R.length → gOddPath T K R ∈ G)
    (hG_even : ∀ {a b : V} (R : T.Walk a b), R.IsPath → a < b → Even R.length →
      gEvenPath T K R ∅ ∈ G)
    {u₁ u₂ v₁ v₂ : V} {P : T.Walk u₁ u₂} {Q : T.Walk v₁ v₂} {O : Finset V}
    (hG_tree : O = ∅ ∨ treeGroebnerSet T K ⊆ G) (hP : P.IsPath) (hQ : Q.IsPath)
    (hu : u₁ < u₂) (hv : v₁ < v₂) (hPodd : Odd P.length) (hQev : Even Q.length)
    (hO : IsOddSubset Q O) (hnd : ¬ Disjoint ((lssOrder V).degree (gOddPath T K P)).support
      ((lssOrder V).degree (gEvenPath T K Q O)).support) :
    (lssOrder V).IsRemainder
      ((lssOrder V).sPolynomial (gOddPath T K P) (gEvenPath T K Q O)) G 0 := by
  by_cases hv1 : v₁ = u₁
  · subst hv1; rw [← gOddPath_reverse T K P] at hnd ⊢
    exact sPoly_odd_even_shared hT hG_odd (ne_of_lt hu).symm hv hP.reverse hQ
      (by simpa using hPodd) hQev hO hG_tree hnd
  · by_cases hv2 : v₁ = u₂
    · subst hv2; exact sPoly_odd_even_shared hT hG_odd (ne_of_lt hu) hv hP hQ hPodd hQev
        hO hG_tree hnd
    · let L := (lssOrder V).degree (gOddPath T K P) ⊔ (lssOrder V).degree (gEvenPath T K Q O)
      obtain ⟨hL1, hL2⟩ := tsub_quad L (Sum.inl u₁) (Sum.inl u₂) (Sum.inl v₁) (Sum.inr v₂)
        (by simp [ne_of_lt hu]) (by simp [Ne.symm hv1]) (by simp) (by simp [Ne.symm hv2])
        (by simp) (by simp)
        ((le_sup_left : _ ≤ L) (Sum.inl u₁) |>.trans' (by rw [degree_gOddPath]; simp))
        ((le_sup_left : _ ≤ L) (Sum.inl u₂) |>.trans' (by rw [degree_gOddPath]; simp))
        ((le_sup_right : _ ≤ L) (Sum.inl v₁) |>.trans' (by rw [degree_gEvenPath T K hv]; simp))
        ((le_sup_right : _ ≤ L) (Sum.inr v₂) |>.trans' (by rw [degree_gEvenPath T K hv]; simp))
      let G₀ : V ⊕ V →₀ ℕ := L - (Finsupp.single (Sum.inl u₁) 1 + Finsupp.single (Sum.inl u₂) 1 +
        (Finsupp.single (Sum.inl v₁) 1 + Finsupp.single (Sum.inr v₂) 1))
      let f₁ : MvPolynomial (V ⊕ V) K := MvPolynomial.monomial
        (G₀ + Finsupp.single (Sum.inr u₁) 1 + Finsupp.single (Sum.inr u₂) 1) 1 *
        (xVar v₁ * yVar v₂ - xVar v₂ * yVar v₁)
      let f₂ : MvPolynomial (V ⊕ V) K := MvPolynomial.monomial
        (G₀ + Finsupp.single (Sum.inl v₂) 1 + Finsupp.single (Sum.inr v₁) 1) 1 *
        (xVar u₁ * xVar u₂ + yVar u₁ * yVar u₂)
      have hseq : (lssOrder V).sPolynomial (gOddPath T K P) (gEvenPath T K Q O) = f₁ + f₂ := by
        rw [sPoly_odd_even_eq hv, hL1, hL2]; dsimp only [f₁, f₂]
        simp only [monomial_add_single_mul, xVar_apply, yVar_apply]; ring
      have hf₁_ne : f₁ ≠ 0 := mul_ne_zero (by simp) (skewTwoGen_ne_zero K hv)
      have hf₂_ne : f₂ ≠ 0 := mul_ne_zero (by simp) (lssTwoGen_binomial_ne_zero K u₁ u₂)
      have hdeg_ne : (lssOrder V).degree f₁ ≠ (lssOrder V).degree f₂ := fun heq ↦ by
        have hs := congrArg (fun d : V ⊕ V →₀ ℕ ↦
          (d.comapDomain Sum.inl Sum.inl_injective.injOn).sum fun _ k ↦ k) heq
        dsimp only [f₁, f₂] at hs
        rw [lssOrder_degree_monomial_mul_of_ne_zero _ (skewTwoGen_ne_zero K hv),
          lssOrder_degree_monomial_mul_of_ne_zero _ (lssTwoGen_binomial_ne_zero K u₁ u₂),
          degree_skewTwoGen K hv, degree_lssTwoGen_binomial] at hs
        simp only [xSum_add, comap_inl_single_inl, comap_inl_single_inr,
          Finsupp.sum_single_index, Finsupp.sum_zero_index] at hs; omega
      have hL_empty : O = ∅ →
          L = (lssOrder V).degree (gOddPath T K P) ⊔ (lssOrder V).degree (gEvenPath T K Q ∅) :=
        fun h ↦ by dsimp only [L]; rw [h]
      rw [hseq]
      refine isRemainder_zero_add ?_ ?_ fun _ ↦ (degree_add_bounds_of_ne hf₁_ne hf₂_ne hdeg_ne).2
      · refine rem_even_of_mode hG_even Q hQ (ne_of_lt hv) hQev _
          (hG_tree.imp (fun hO0 w hw ↦ ?_) fun hsub ↦ ⟨hsub, fun w hw ↦ ?_⟩)
        · have ⟨hwQ, hwv1, hwv2⟩ := mem_interiorVertices.mp hw
          dsimp only [G₀]; rw [hL_empty hO0, add_assoc]
          exact hasY_sub_add (Or.inl (le_trans ((one_le_deg_even_of_supp hv ∅ hwQ).2 hwv1
            (by simp)) ((le_sup_right : _ ≤ (_ : V ⊕ V →₀ ℕ)) _))) (Or.inl (by simp [hwv2]))
        · have ⟨hwQ, hwv1, hwv2⟩ := mem_interiorVertices.mp hw; rw [add_assoc]
          exact hasVar_sub_add ((one_le_deg_even_of_supp hv O hwQ).1.imp
            (le_trans · ((le_sup_right : _ ≤ L) _)) (le_trans · ((le_sup_right : _ ≤ L) _)))
            (by by_cases h1 : w = u₁; · right; right; simp [Finsupp.add_apply, h1]
                · by_cases h2 : w = u₂; · right; right; simp [Finsupp.add_apply, h2]
                  · left; simp [Finsupp.add_apply, h1, h2, hwv1])
            (Or.inl (by simp [hwv2]))
      · have hP_cov : ∀ z ∈ interiorVertices P, z ≠ v₂ → 1 ≤ (G₀ + Finsupp.single (Sum.inl v₂) 1 +
            Finsupp.single (Sum.inr v₁) 1 : V ⊕ V →₀ ℕ) (Sum.inr z) := fun z hz hzv2 ↦ by
          rw [add_assoc]; exact hasY_sub_add (Or.inl (le_trans ((one_le_deg_odd_of_supp
            (mem_interiorVertices.mp hz).1).2 (mem_interiorVertices.mp hz).2.1
            (mem_interiorVertices.mp hz).2.2) ((le_sup_left : _ ≤ L) _)))
            (Or.inl (by simp [Finsupp.add_apply, hzv2]))
        rcases hG_tree with rfl | hsub
        · by_cases hv2P : v₂ ∈ interiorVertices P
          · exact isRemainder_oddBinomial_of_single_x hG_odd hG_even P hP hPodd hv2P
              (by simp [Finsupp.add_apply]) hP_cov
          · exact isRemainder_oddBinomial_of_y hG_odd P hP (ne_of_lt hu) hPodd
              fun z hz ↦ hP_cov z hz fun h ↦ hv2P (h ▸ hz)
        · refine ((isRemainder_binomial_path_zero P hP (ne_of_lt hu) _ fun z hz ↦ ?_).1
              hPodd).zero_mono hsub
          by_cases hzv2 : z = v₂
          · subst hzv2; left; simp [Finsupp.add_apply]
          · right; exact hP_cov z hz hzv2

/-- Zero-remainder S-polynomial reduction for two even-length path polynomials when endpoints match
or have opposite 2-coloring in the tree (with case (4a) supplied via `h4a`). -/
theorem sPoly_even_even_shared {V : Type*} {T : SimpleGraph V} {K : Type*} [Field K]
    [LinearOrder V] [WellFoundedGT V] (hT : T.IsTree) {G : Set (MvPolynomial (V ⊕ V) K)}
    (hG_odd : ∀ {a b : V} (R : T.Walk a b), R.IsPath → a < b → Odd R.length → gOddPath T K R ∈ G)
    (hG_even : ∀ {a b : V} (R : T.Walk a b), R.IsPath → a < b → Even R.length →
      gEvenPath T K R ∅ ∈ G)
    {u₁ u₂ v₁ v₂ : V} {P : T.Walk u₁ u₂} {Q : T.Walk v₁ v₂} {O_P O_Q : Finset V}
    (hSub : treeGroebnerSet T K ⊆ G ∨
      (O_P = ∅ ∧ O_Q = ∅ ∧ ∀ (R : T.Walk u₁ v₁), R.IsPath → u₂ ∉ interiorVertices R))
    (hP : P.IsPath) (hQ : Q.IsPath) (hu : u₁ < u₂) (hv : v₁ < v₂) (huv : u₁ ≤ v₁)
    (hPev : Even P.length) (hQev : Even Q.length) (hOP : IsOddSubset P O_P)
    (hOQ : IsOddSubset Q O_Q)
    (hnd : ¬ Disjoint ((lssOrder V).degree (gEvenPath T K P O_P)).support
      ((lssOrder V).degree (gEvenPath T K Q O_Q)).support)
    (h4a : u₁ < v₁ → u₂ ≠ v₂ → hT.coloringTwo u₁ = hT.coloringTwo v₁ →
      (lssOrder V).IsRemainder
        ((lssOrder V).sPolynomial (gEvenPath T K P O_P) (gEvenPath T K Q O_Q)) G 0) :
    (lssOrder V).IsRemainder
      ((lssOrder V).sPolynomial (gEvenPath T K P O_P) (gEvenPath T K Q O_Q)) G 0 := by
  let L := (lssOrder V).degree (gEvenPath T K P O_P) ⊔
    (lssOrder V).degree (gEvenPath T K Q O_Q)
  have hL_empty : O_P = ∅ → O_Q = ∅ →
      L = (lssOrder V).degree (gEvenPath T K P ∅) ⊔ (lssOrder V).degree (gEvenPath T K Q ∅) :=
    fun h1 h2 ↦ by dsimp only [L]; rw [h1, h2]
  by_cases h11 : u₁ = v₁
  · subst h11; by_cases h22 : u₂ = v₂
    · subst h22; rw [sPoly_even_even_eq hu hv, sub_self]; simp
    · obtain ⟨hL1, hL2⟩ := tsub_triple L (Sum.inr u₂) (Sum.inr v₂) (Sum.inl u₁)
        (by simp [h22]) (by simp) (by simp)
        ((le_sup_left : _ ≤ L) (Sum.inr u₂) |>.trans' (by rw [degree_gEvenPath T K hu]; simp))
        ((le_sup_right : _ ≤ L) (Sum.inr v₂) |>.trans' (by rw [degree_gEvenPath T K hv]; simp))
      let L₀ := L - (Finsupp.single (Sum.inr u₂) 1 + Finsupp.single (Sum.inr v₂) 1 +
        Finsupp.single (Sum.inl u₁) 1)
      rw [sPoly_even_even_eq hu hv,
        add_comm (Finsupp.single (Sum.inl u₁) 1) (Finsupp.single (Sum.inr v₂) 1),
        add_comm (Finsupp.single (Sum.inl u₁) 1) (Finsupp.single (Sum.inr u₂) 1), hL1, hL2,
        show MvPolynomial.monomial (L₀ + Finsupp.single (Sum.inr u₂) 1) (1 : K) *
            (xVar v₂ * yVar u₁) -
          MvPolynomial.monomial (L₀ + Finsupp.single (Sum.inr v₂) 1) 1 * (xVar u₂ * yVar u₁) =
          -(MvPolynomial.monomial (L₀ + Finsupp.single (Sum.inr u₁) 1) 1 *
            (xVar u₂ * yVar v₂ - xVar v₂ * yVar u₂)) by
        simp only [monomial_add_single_mul, xVar_apply, yVar_apply]; ring]
      obtain ⟨R, hR, hRsup⟩ := exists_path_support_subset_union P Q P.start_mem_support
        Q.start_mem_support P.end_mem_support Q.end_mem_support
      have hRev : Even R.length := (even_length_iff_coloringTwo_eq hT R).mpr
        (((even_length_iff_coloringTwo_eq hT P).mp hPev).symm.trans
          ((even_length_iff_coloringTwo_eq hT Q).mp hQev))
      rcases hSub with hsub | ⟨hOP0, hOQ0, _⟩
      · refine (rem_even_of_mode hG_even R hR h22 hRev _ (Or.inr ⟨hsub, fun w hw ↦ ?_⟩)).zero_neg
        have ⟨hwR, hwu2, hwv2⟩ := mem_interiorVertices.mp hw
        by_cases hwu1 : w = u₁
        · subst hwu1; right; simp
        · exact hasVar_sub_add (one_le_sup_even_even hu hv O_P O_Q (hRsup w hwR))
            (Or.inl (by simp [hwu1])) (Or.inl (by simp [hwu2, hwv2]))
      · refine (rem_even_of_mode hG_even R hR h22 hRev _ (Or.inl fun w hw ↦ ?_)).zero_neg
        have ⟨hwR, hwu2, hwv2⟩ := mem_interiorVertices.mp hw
        by_cases hwu1 : w = u₁
        · subst hwu1; simp
        · dsimp only [L₀]; rw [hL_empty hOP0 hOQ0]
          exact hasY_sub_add (Or.inl (one_le_sup_even_even_y hu hv (hRsup w hwR) hwu1 hwu1))
            (Or.inl (by simp [hwu2, hwv2]))
  · have hu1v1 : u₁ < v₁ := lt_of_le_of_ne huv h11
    by_cases h22 : u₂ = v₂
    · subst h22
      obtain ⟨hL1, hL2⟩ := tsub_triple L (Sum.inl u₁) (Sum.inl v₁) (Sum.inr u₂)
        (by simp [h11]) (by simp) (by simp)
        ((le_sup_left : _ ≤ L) (Sum.inl u₁) |>.trans' (by rw [degree_gEvenPath T K hu]; simp))
        ((le_sup_right : _ ≤ L) (Sum.inl v₁) |>.trans' (by rw [degree_gEvenPath T K hv]; simp))
      let L₀ := L - (Finsupp.single (Sum.inl u₁) 1 + Finsupp.single (Sum.inl v₁) 1 +
        Finsupp.single (Sum.inr u₂) 1)
      rw [sPoly_even_even_eq hu hv, hL1, hL2, show MvPolynomial.monomial
          (L₀ + Finsupp.single (Sum.inl u₁) 1) (1 : K) * (xVar u₂ * yVar v₁) -
          MvPolynomial.monomial (L₀ + Finsupp.single (Sum.inl v₁) 1) 1 * (xVar u₂ * yVar u₁) =
          MvPolynomial.monomial (L₀ + Finsupp.single (Sum.inl u₂) 1) 1 *
            (xVar u₁ * yVar v₁ - xVar v₁ * yVar u₁) by
        simp only [monomial_add_single_mul, xVar_apply, yVar_apply]; ring]
      obtain ⟨R, hR, hRsup⟩ := exists_path_support_subset_union P Q P.end_mem_support
        Q.end_mem_support P.start_mem_support Q.start_mem_support
      have hRev : Even R.length := (even_length_iff_coloringTwo_eq hT R).mpr
        (((even_length_iff_coloringTwo_eq hT P).mp hPev).trans
          ((even_length_iff_coloringTwo_eq hT Q).mp hQev).symm)
      rcases hSub with hsub | ⟨hOP0, hOQ0, hno⟩
      · refine rem_even_of_mode hG_even R hR h11 hRev _ (Or.inr ⟨hsub, fun w hw ↦ ?_⟩)
        have ⟨hwR, hwu1, hwv1⟩ := mem_interiorVertices.mp hw
        by_cases hwu2 : w = u₂
        · subst hwu2; left; simp
        · exact hasVar_sub_add (one_le_sup_even_even hu hv O_P O_Q (hRsup w hwR))
            (Or.inl (by simp [hwu1, hwv1])) (Or.inl (by simp [hwu2]))
      · refine rem_even_of_mode hG_even R hR h11 hRev _ (Or.inl fun w hw ↦ ?_)
        have ⟨hwR, hwu1, hwv1⟩ := mem_interiorVertices.mp hw
        dsimp only [L₀]; rw [hL_empty hOP0 hOQ0]
        exact hasY_sub_add (Or.inl (one_le_sup_even_even_y hu hv (hRsup w hwR) hwu1 hwv1))
          (Or.inl (by simp [show w ≠ u₂ from fun h ↦ hno R hR (h ▸ hw)]))
    · by_cases hcol : hT.coloringTwo u₁ = hT.coloringTwo v₁
      · exact h4a hu1v1 h22 hcol
      · obtain ⟨hL1, hL2⟩ := tsub_quad L (Sum.inl u₁) (Sum.inr u₂) (Sum.inl v₁) (Sum.inr v₂)
          (by simp) (by simp [h11]) (by simp) (by simp) (by simp [h22]) (by simp)
          ((le_sup_left : _ ≤ L) (Sum.inl u₁) |>.trans' (by rw [degree_gEvenPath T K hu]; simp))
          ((le_sup_left : _ ≤ L) (Sum.inr u₂) |>.trans' (by rw [degree_gEvenPath T K hu]; simp))
          ((le_sup_right : _ ≤ L) (Sum.inl v₁) |>.trans' (by rw [degree_gEvenPath T K hv]; simp))
          ((le_sup_right : _ ≤ L) (Sum.inr v₂) |>.trans' (by rw [degree_gEvenPath T K hv]; simp))
        let G₀ : V ⊕ V →₀ ℕ := L - (Finsupp.single (Sum.inl u₁) 1 + Finsupp.single (Sum.inr u₂) 1 +
          (Finsupp.single (Sum.inl v₁) 1 + Finsupp.single (Sum.inr v₂) 1))
        let f₁ : MvPolynomial (V ⊕ V) K := MvPolynomial.monomial
          (G₀ + Finsupp.single (Sum.inr u₂) 1 + Finsupp.single (Sum.inr v₁) 1) 1 *
          (xVar u₁ * xVar v₂ + yVar u₁ * yVar v₂)
        let f₂ : MvPolynomial (V ⊕ V) K := MvPolynomial.monomial
          (G₀ + Finsupp.single (Sum.inr u₁) 1 + Finsupp.single (Sum.inr v₂) 1) 1 *
          (xVar u₂ * xVar v₁ + yVar u₂ * yVar v₁)
        have hseq : (lssOrder V).sPolynomial (gEvenPath T K P O_P) (gEvenPath T K Q O_Q) =
            f₁ - f₂ := by
          rw [sPoly_even_even_eq hu hv, hL1, hL2]; dsimp only [f₁, f₂]
          simp only [monomial_add_single_mul, xVar_apply, yVar_apply]; ring
        have hf₁_ne : f₁ ≠ 0 := mul_ne_zero (by simp) (lssTwoGen_binomial_ne_zero K u₁ v₂)
        have hf₂_ne : f₂ ≠ 0 := mul_ne_zero (by simp) (lssTwoGen_binomial_ne_zero K u₂ v₁)
        have hdeg_ne : (lssOrder V).degree f₁ ≠ (lssOrder V).degree f₂ := fun heq ↦ by
          have hu1 := congrArg (fun d : V ⊕ V →₀ ℕ ↦ d (Sum.inl u₁)) heq; dsimp only [f₁, f₂] at hu1
          rw [lssOrder_degree_monomial_mul_of_ne_zero _ (lssTwoGen_binomial_ne_zero K u₁ v₂),
            lssOrder_degree_monomial_mul_of_ne_zero _ (lssTwoGen_binomial_ne_zero K u₂ v₁),
            degree_lssTwoGen_binomial, degree_lssTwoGen_binomial] at hu1
          simp [(ne_of_lt hu).symm, Ne.symm h11] at hu1
        obtain ⟨z, hzP, hzQ⟩ := exists_shared_mem_support
          (fun z hz ↦ mem_supp_of_deg_even hu (hOP.subset_interiorVertices hP) z hz)
          (fun z hz ↦ mem_supp_of_deg_even hv (hOQ.subset_interiorVertices hQ) z hz) hnd
        obtain ⟨R₁, hR₁, hR₁sup⟩ := exists_path_support_subset_union P Q hzP hzQ
          P.start_mem_support Q.end_mem_support
        obtain ⟨R₂, hR₂, hR₂sup⟩ := exists_path_support_subset_union P Q hzP hzQ
          P.end_mem_support Q.start_mem_support
        have hR₁odd : Odd R₁.length := (odd_length_iff_coloringTwo_ne hT R₁).mpr fun h ↦
          hcol (h.trans ((even_length_iff_coloringTwo_eq hT Q).mp hQev).symm)
        have hR₂odd : Odd R₂.length := (odd_length_iff_coloringTwo_ne hT R₂).mpr fun h ↦
          hcol (((even_length_iff_coloringTwo_eq hT P).mp hPev).trans h)
        have hne21 : u₂ ≠ v₁ := fun h ↦ hcol (h ▸ (even_length_iff_coloringTwo_eq hT P).mp hPev)
        rw [hseq]
        refine isRemainder_zero_sub ?_ ?_ fun _ ↦ (degree_sub_bounds_of_ne hf₁_ne hf₂_ne hdeg_ne).2
        · rcases hSub with hsub | ⟨hOP0, hOQ0, _⟩
          · refine rem_odd_of_mode hG_odd R₁ hR₁ (ne_of_lt (lt_trans hu1v1 hv)) hR₁odd _
              (Or.inr ⟨hsub, fun w hw ↦ ?_⟩)
            have ⟨hwR, hwu1, hwv2⟩ := mem_interiorVertices.mp hw; rw [add_assoc]
            exact hasVar_sub_add (one_le_sup_even_even hu hv O_P O_Q (hR₁sup w hwR))
              (by by_cases hv1 : w = v₁; · right; right; simp [hv1]
                  · left; simp [Finsupp.add_apply, hwu1, hv1])
              (by by_cases hu2 : w = u₂; · right; right; simp [hu2]
                  · left; simp [Finsupp.add_apply, hu2, hwv2])
          · refine rem_odd_of_mode hG_odd R₁ hR₁ (ne_of_lt (lt_trans hu1v1 hv)) hR₁odd _
              (Or.inl fun w hw ↦ ?_)
            have ⟨hwR, hwu1, hwv2⟩ := mem_interiorVertices.mp hw
            by_cases hwv1 : w = v₁; · subst hwv1; simp
            · by_cases hwu2 : w = u₂
              · subst hwu2; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
              · dsimp only [G₀]; rw [hL_empty hOP0 hOQ0, add_assoc]
                exact hasY_sub_add (Or.inl (one_le_sup_even_even_y hu hv
                  (hR₁sup w hwR) hwu1 hwv1)) (Or.inl (by simp [hwu2, hwv2]))
        · rcases hSub with hsub | ⟨hOP0, hOQ0, _⟩
          · refine rem_odd_of_mode hG_odd R₂ hR₂ hne21 hR₂odd _
              (Or.inr ⟨hsub, fun w hw ↦ ?_⟩)
            have ⟨hwR, hwu2, hwv1⟩ := mem_interiorVertices.mp hw; rw [add_assoc]
            exact hasVar_sub_add (one_le_sup_even_even hu hv O_P O_Q (hR₂sup w hwR))
              (by by_cases hu1 : w = u₁; · right; right; simp [hu1]
                  · left; simp [Finsupp.add_apply, hu1, hwv1])
              (by by_cases hv2 : w = v₂; · right; right; simp [hv2]
                  · left; simp [Finsupp.add_apply, hwu2, hv2])
          · refine rem_odd_of_mode hG_odd R₂ hR₂ hne21 hR₂odd _ (Or.inl fun w hw ↦ ?_)
            have ⟨hwR, hwu2, hwv1⟩ := mem_interiorVertices.mp hw
            by_cases hwu1 : w = u₁
            · subst hwu1; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
            · by_cases hwv2 : w = v₂; · subst hwv2; simp
              · dsimp only [G₀]; rw [hL_empty hOP0 hOQ0, add_assoc]
                exact hasY_sub_add (Or.inl (one_le_sup_even_even_y hu hv
                  (hR₂sup w hwR) hwu1 hwv1)) (Or.inl (by simp [hwu2, hwv2]))

/-- Zero-remainder S-polynomial reduction in case (4a) modulo `treeGroebnerSet T K`. -/
theorem sPoly_even_even_tree_4a {V : Type*} {T : SimpleGraph V} {K : Type*} [Field K]
    [LinearOrder V] [WellFoundedGT V] (hT : T.IsTree) {u₁ u₂ v₁ v₂ : V}
    {P : T.Walk u₁ u₂} {Q : T.Walk v₁ v₂} {O_P O_Q : Finset V}
    (hP : P.IsPath) (hQ : Q.IsPath) (hu : u₁ < u₂) (hv : v₁ < v₂) (hu1v1 : u₁ < v₁)
    (h22 : u₂ ≠ v₂) (hPev : Even P.length) (hQev : Even Q.length)
    (hOP : IsOddSubset P O_P) (hOQ : IsOddSubset Q O_Q)
    (hcol : hT.coloringTwo u₁ = hT.coloringTwo v₁)
    (hnd : ¬ Disjoint ((lssOrder V).degree (gEvenPath T K P O_P)).support
      ((lssOrder V).degree (gEvenPath T K Q O_Q)).support) :
    (lssOrder V).IsRemainder ((lssOrder V).sPolynomial
      (gEvenPath T K P O_P) (gEvenPath T K Q O_Q)) (treeGroebnerSet T K) 0 := by
  let L := (lssOrder V).degree (gEvenPath T K P O_P) ⊔
    (lssOrder V).degree (gEvenPath T K Q O_Q)
  obtain ⟨hL1, hL2⟩ := tsub_quad L (Sum.inl u₁) (Sum.inr u₂) (Sum.inl v₁) (Sum.inr v₂)
    (by simp) (by simp [ne_of_lt hu1v1]) (by simp) (by simp) (by simp [h22]) (by simp)
    ((le_sup_left : _ ≤ L) (Sum.inl u₁) |>.trans' (by rw [degree_gEvenPath T K hu]; simp))
    ((le_sup_left : _ ≤ L) (Sum.inr u₂) |>.trans' (by rw [degree_gEvenPath T K hu]; simp))
    ((le_sup_right : _ ≤ L) (Sum.inl v₁) |>.trans' (by rw [degree_gEvenPath T K hv]; simp))
    ((le_sup_right : _ ≤ L) (Sum.inr v₂) |>.trans' (by rw [degree_gEvenPath T K hv]; simp))
  let G₀ : V ⊕ V →₀ ℕ := L - (Finsupp.single (Sum.inl u₁) 1 + Finsupp.single (Sum.inr u₂) 1 +
    (Finsupp.single (Sum.inl v₁) 1 + Finsupp.single (Sum.inr v₂) 1))
  let f₁ : MvPolynomial (V ⊕ V) K := MvPolynomial.monomial
    (G₀ + Finsupp.single (Sum.inl v₂) 1 + Finsupp.single (Sum.inr u₂) 1) 1 *
    (xVar u₁ * yVar v₁ - xVar v₁ * yVar u₁)
  let f₂ : MvPolynomial (V ⊕ V) K := MvPolynomial.monomial
    (G₀ + Finsupp.single (Sum.inl v₁) 1 + Finsupp.single (Sum.inr u₁) 1) 1 *
    (xVar v₂ * yVar u₂ - xVar u₂ * yVar v₂)
  have hseq : (lssOrder V).sPolynomial (gEvenPath T K P O_P) (gEvenPath T K Q O_Q) = f₁ + f₂ := by
    rw [sPoly_even_even_eq hu hv, hL1, hL2]; dsimp only [f₁, f₂]
    simp only [monomial_add_single_mul, xVar_apply, yVar_apply]; ring
  have hne2 : (xVar v₂ * yVar u₂ - xVar u₂ * yVar v₂ : MvPolynomial (V ⊕ V) K) ≠ 0 := by
    rcases lt_or_gt_of_ne h22 with h | h
    · rw [show (xVar v₂ * yVar u₂ - xVar u₂ * yVar v₂ : MvPolynomial (V ⊕ V) K) =
        -(xVar u₂ * yVar v₂ - xVar v₂ * yVar u₂) by ring]
      exact neg_ne_zero.mpr (skewTwoGen_ne_zero K h)
    · exact skewTwoGen_ne_zero K h
  have hf₁_ne : f₁ ≠ 0 := mul_ne_zero (by simp) (skewTwoGen_ne_zero K hu1v1)
  have hf₂_ne : f₂ ≠ 0 := mul_ne_zero (by simp) hne2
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
    simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, Sum.inl.injEq,
      (ne_of_lt hu1v1).symm, (ne_of_lt (lt_trans hu1v1 hv)).symm, hd2, add_zero] at hu1; omega
  obtain ⟨z, hzP, hzQ⟩ := exists_shared_mem_support
    (fun z hz ↦ mem_supp_of_deg_even hu (hOP.subset_interiorVertices hP) z hz)
    (fun z hz ↦ mem_supp_of_deg_even hv (hOQ.subset_interiorVertices hQ) z hz) hnd
  obtain ⟨R₁, hR₁, hR₁sup⟩ := exists_path_support_subset_union P Q hzP hzQ
    P.start_mem_support Q.start_mem_support
  obtain ⟨R₂, hR₂, hR₂sup⟩ := exists_path_support_subset_union P Q hzP hzQ
    P.end_mem_support Q.end_mem_support
  have hR₁ev : Even R₁.length := (even_length_iff_coloringTwo_eq hT R₁).mpr hcol
  have hR₂ev : Even R₂.length := (even_length_iff_coloringTwo_eq hT R₂).mpr
    (((even_length_iff_coloringTwo_eq hT P).mp hPev).symm.trans
      (hcol.trans ((even_length_iff_coloringTwo_eq hT Q).mp hQev)))
  rw [hseq]
  refine isRemainder_zero_add ?_ ?_ fun _ ↦ (degree_add_bounds_of_ne hf₁_ne hf₂_ne hdeg_ne).2
  · refine (isRemainder_binomial_path_zero R₁ hR₁ (ne_of_lt hu1v1) _ fun w hw ↦ ?_).2 hR₁ev
    have ⟨hwR, hwu1, hwv1⟩ := mem_interiorVertices.mp hw; dsimp only [G₀]; rw [add_assoc]
    exact hasVar_sub_add (one_le_sup_even_even hu hv O_P O_Q (hR₁sup w hwR))
      (Or.inl (by simp [Finsupp.add_apply, hwu1, hwv1]))
      (by by_cases hv2 : w = v₂; · right; left; simp [Finsupp.add_apply, hv2]
          · by_cases hu2 : w = u₂; · right; right; simp [Finsupp.add_apply, hu2]
            · left; simp [Finsupp.add_apply, hv2, hu2])
  · refine (isRemainder_binomial_path_zero R₂.reverse hR₂.reverse h22.symm _ fun w hw ↦ ?_).2
      (by simpa using hR₂ev)
    rw [interiorVertices_reverse] at hw; have ⟨hwR, hwu2, hwv2⟩ := mem_interiorVertices.mp hw
    dsimp only [G₀]; rw [add_assoc]
    exact hasVar_sub_add (one_le_sup_even_even hu hv O_P O_Q (hR₂sup w hwR))
      (by by_cases hv1 : w = v₁; · right; left; simp [Finsupp.add_apply, hv1]
          · by_cases hu1 : w = u₁; · right; right; simp [Finsupp.add_apply, hu1]
            · left; simp [Finsupp.add_apply, hv1, hu1])
      (Or.inl (by simp [Finsupp.add_apply, hwu2, hwv2]))

/-- **Theorem 2.1 (`main.tex:157–391`)**: For any tree `T` with a well-founded linear order on
`V` and any field `K`, `treeGroebnerSet T K` is a Gröbner basis of `lssTwoIdeal T K` with
respect to `lssOrder V`. -/
theorem groebnerBasis_treeGroebnerSet {V : Type*} {T : SimpleGraph V} (K : Type*) [Field K]
    [LinearOrder V] [WellFoundedGT V] (hT : T.IsTree) :
    (lssOrder V).IsGroebnerBasis (treeGroebnerSet T K) (lssTwoIdeal T K) := by
  rw [← ideal_span_treeGroebnerSet_eq_lssTwoIdeal T K]
  refine MonomialOrder.isGroebnerBasis_span_of_isRemainder_sPolynomial_zero_of_not_disjoint
    (fun g hg _ ↦ ?_) (fun g₁ hg₁ g₂ hg₂ hne hnd ↦ ?_)
  · rw [mem_treeGroebnerSet_iff] at hg
    rcases hg with ⟨u, v, P, _, huv, ⟨_, rfl⟩ | ⟨_, O, _, rfl⟩⟩
    · rw [leadingCoeff_gOddPath]; exact isUnit_one
    · rw [leadingCoeff_gEvenPath T K huv]; exact isUnit_one
  · have hG_odd : ∀ {a b : V} (R : T.Walk a b), R.IsPath → a < b → Odd R.length →
        gOddPath T K R ∈ treeGroebnerSet T K := fun R hR hab ho ↦
      (mem_treeGroebnerSet_iff T K).mpr ⟨_, _, R, hR, hab, Or.inl ⟨ho, rfl⟩⟩
    have hG_even : ∀ {a b : V} (R : T.Walk a b), R.IsPath → a < b → Even R.length →
        gEvenPath T K R ∅ ∈ treeGroebnerSet T K := fun R hR hab he ↦
      (mem_treeGroebnerSet_iff T K).mpr ⟨_, _, R, hR, hab, Or.inr ⟨he, ∅, isOddSubset_empty R, rfl⟩⟩
    rw [mem_treeGroebnerSet_iff] at hg₁ hg₂
    rcases hg₁ with ⟨u₁, u₂, P, hP, hu, ⟨hPodd, rfl⟩ | ⟨hPev, O_P, hOP, rfl⟩⟩ <;>
      rcases hg₂ with ⟨v₁, v₂, Q, hQ, hv, ⟨hQodd, rfl⟩ | ⟨hQev, O_Q, hOQ, rfl⟩⟩
    · exact sPoly_odd_odd hT hG_odd hG_even hP hQ hu hv hPodd hQodd hne hnd
    · exact sPoly_odd_even hT hG_odd hG_even (Or.inr Set.Subset.rfl) hP hQ hu hv hPodd hQev hOQ hnd
    · rw [MonomialOrder.isRemainder_sPolynomial_zero_comm]
      exact sPoly_odd_even hT hG_odd hG_even (Or.inr Set.Subset.rfl) hQ hP hv hu hQodd hPev hOP
        fun h ↦ hnd h.symm
    · rcases le_total u₁ v₁ with huv | hvu
      · exact sPoly_even_even_shared hT hG_odd hG_even (Or.inl Set.Subset.rfl) hP hQ hu hv huv
          hPev hQev hOP hOQ hnd fun hu1v1 h22 hcol ↦
          sPoly_even_even_tree_4a hT hP hQ hu hv hu1v1 h22 hPev hQev hOP hOQ hcol hnd
      · rw [MonomialOrder.isRemainder_sPolynomial_zero_comm]
        exact sPoly_even_even_shared hT hG_odd hG_even (Or.inl Set.Subset.rfl) hQ hP hv hu hvu
          hQev hPev hOQ hOP (fun h ↦ hnd h.symm) fun hv1u1 h22 hcol ↦
          sPoly_even_even_tree_4a hT hQ hP hv hu hv1u1 h22 hQev hPev hOQ hOP hcol
            fun h ↦ hnd h.symm

private lemma lex_mapDomain_lt_iff_of_lt_iff {V : Type*} {n : ℕ} [LinearOrder V] [WellFoundedGT V]
    (ℓ : V ≃ Fin n) (hℓ : ∀ a b : V, a < b ↔ ℓ a < ℓ b) (a b : V →₀ ℕ) :
    a ≺[MonomialOrder.lex] b ↔ a.mapDomain ℓ ≺[MonomialOrder.lex] b.mapDomain ℓ := by
  simp only [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff, ofLex_toLex]
  constructor
  · rintro ⟨v, hlt, hv⟩
    refine ⟨ℓ v, fun u hu ↦ ?_, by simpa [Finsupp.mapDomain_equiv_apply] using hv⟩
    have hu' : ℓ.symm u < v := (hℓ _ _).mpr (by simpa using hu)
    simpa [Finsupp.mapDomain_equiv_apply] using hlt (ℓ.symm u) hu'
  · rintro ⟨u, hlt, hu⟩
    refine ⟨ℓ.symm u, fun v hv ↦ ?_, by simpa [Finsupp.mapDomain_equiv_apply] using hu⟩
    have hv' : ℓ v < u := by simpa using (hℓ v (ℓ.symm u)).mp hv
    simpa [Finsupp.mapDomain_equiv_apply] using hlt (ℓ v) hv'

private lemma comap_mapDomain_sumCongr {V : Type*} {n : ℕ} (ℓ : V ≃ Fin n) (a : V ⊕ V →₀ ℕ) :
    (a.mapDomain (Equiv.sumCongr ℓ ℓ)).comapDomain Sum.inl Sum.inl_injective.injOn =
      (a.comapDomain Sum.inl Sum.inl_injective.injOn).mapDomain ℓ ∧
    (a.mapDomain (Equiv.sumCongr ℓ ℓ)).comapDomain Sum.inr Sum.inr_injective.injOn =
      (a.comapDomain Sum.inr Sum.inr_injective.injOn).mapDomain ℓ := by
  constructor <;> ext k <;>
    simp only [Finsupp.comapDomain_apply, Finsupp.mapDomain_equiv_apply] <;> rfl

/-- Comparison between `lssOrder V` and `lssOrderOfLabeling ℓ` when `ℓ` is order-preserving. -/
theorem lssOrder_lt_iff_lssOrderOfLabeling_lt {V : Type*} {n : ℕ} [LinearOrder V]
    [WellFoundedGT V] (ℓ : V ≃ Fin n) (hℓ : ∀ a b : V, a < b ↔ ℓ a < ℓ b)
    (a b : V ⊕ V →₀ ℕ) : a ≺[lssOrder V] b ↔ a ≺[lssOrderOfLabeling ℓ] b := by
  rw [lssOrderOfLabeling_lt_iff, lssOrder_lt_iff, lssOrder_lt_iff,
    (comap_mapDomain_sumCongr ℓ a).1, (comap_mapDomain_sumCongr ℓ a).2,
    (comap_mapDomain_sumCongr ℓ b).1, (comap_mapDomain_sumCongr ℓ b).2,
    lex_mapDomain_lt_iff_of_lt_iff ℓ hℓ, lex_mapDomain_lt_iff_of_lt_iff ℓ hℓ,
    (Finsupp.mapDomain_injective ℓ.injective).eq_iff]

/-- Congruence of `IsGroebnerBasis` under monomial orders with identical strict order. -/
theorem isGroebnerBasis_congr_lt {σ R : Type*} [CommSemiring R] {m₁ m₂ : MonomialOrder σ}
    (hlt : ∀ a b : σ →₀ ℕ, a ≺[m₁] b ↔ a ≺[m₂] b) {G : Set (MvPolynomial σ R)}
    {I : Ideal (MvPolynomial σ R)} (h : m₁.IsGroebnerBasis G I) : m₂.IsGroebnerBasis G I := by
  have hdeg : ∀ p : MvPolynomial σ R, m₂.degree p = m₁.degree p := fun p ↦
    MonomialOrder.degree_eq_of_forall_lt (m := m₁) m₂ p fun a ha hne ↦
      (hlt a (m₁.degree p)).mp (lt_of_le_of_ne (m₁.le_degree ha) (m₁.toSyn.injective.ne hne))
  have hlt_eq : ∀ p : MvPolynomial σ R, m₂.leadingTerm p = m₁.leadingTerm p := fun p ↦
    MonomialOrder.leadingTerm_eq_of_degree_eq (m := m₁) m₂ (hdeg p)
  refine MonomialOrder.IsGroebnerBasis.mk h.subset ?_
  rw [show m₂.leadingTerm '' (I : Set (MvPolynomial σ R)) = m₁.leadingTerm '' I by
      ext x; simp [hlt_eq],
    show m₂.leadingTerm '' G = m₁.leadingTerm '' G by ext x; simp [hlt_eq]]
  exact h.span_leadingTerm_image

/-- **Theorem 2.1 (labeled form)**: For any tree `T` with vertex labeling `ℓ : V ≃ Fin n`,
`treeGroebnerSet T K` (with respect to the `ℓ`-induced vertex order) is a Gröbner basis of
`lssTwoIdeal T K` under `lssOrderOfLabeling ℓ`. -/
theorem groebnerBasis_treeGroebnerSet_of_labeling {V : Type*} {n : ℕ} {T : SimpleGraph V}
    (K : Type*) [Field K] (hT : T.IsTree) (ℓ : V ≃ Fin n) :
    let _ : LinearOrder V := LinearOrder.lift' ℓ ℓ.injective
    (lssOrderOfLabeling ℓ).IsGroebnerBasis (treeGroebnerSet T K) (lssTwoIdeal T K) := by
  let _ : LinearOrder V := LinearOrder.lift' ℓ ℓ.injective
  have _ : Finite V := Finite.of_equiv (Fin n) ℓ.symm
  exact isGroebnerBasis_congr_lt
    (lssOrder_lt_iff_lssOrderOfLabeling_lt ℓ fun _ _ ↦ Iff.rfl)
    (groebnerBasis_treeGroebnerSet K hT)

/-- The initial ideal of `lssTwoIdeal T K` under `lssOrder V` is a squarefree monomial ideal
whenever `T` is a tree. -/
theorem isSquarefreeMonomialIdeal_initialIdeal_lssTwoIdeal {V : Type*} {T : SimpleGraph V}
    (K : Type*) [Field K] [LinearOrder V] [WellFoundedGT V] (hT : T.IsTree) :
    MvPolynomial.IsSquarefreeMonomialIdeal ((lssOrder V).initialIdeal (lssTwoIdeal T K)) := by
  rw [(groebnerBasis_treeGroebnerSet K hT).initialIdeal_eq_span]
  have hsf : ∀ g ∈ treeGroebnerSet T K, (lssOrder V).leadingTerm g =
      MvPolynomial.squarefreeMonomial K ((lssOrder V).degree g).support := fun g hg ↦ by
    have hlc : (lssOrder V).leadingCoeff g = 1 := by
      rw [mem_treeGroebnerSet_iff] at hg
      rcases hg with ⟨u, v, P, _, huv, ⟨_, rfl⟩ | ⟨_, O, _, rfl⟩⟩
      · exact leadingCoeff_gOddPath T K P
      · exact leadingCoeff_gEvenPath T K huv P O
    have hsq : ∀ z : V ⊕ V, (lssOrder V).degree g z ≤ 1 := by
      rw [mem_treeGroebnerSet_iff] at hg
      rcases hg with ⟨u, v, P, hP, huv, ⟨_, rfl⟩ | ⟨_, O, hO, rfl⟩⟩
      · exact isSquarefree_degree_gOddPath T K (ne_of_lt huv) P
      · exact isSquarefree_degree_gEvenPath T K huv P (hO.subset_interiorVertices hP)
    rw [MonomialOrder.leadingTerm, hlc, MvPolynomial.squarefreeMonomial_eq_monomial]
    refine congrArg (fun d ↦ MvPolynomial.monomial d (1 : K)) (Finsupp.ext fun z ↦ ?_)
    rw [finset_sum_finsupp_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finsupp.mem_support_iff]
    have := hsq z; split_ifs <;> omega
  rw [show (lssOrder V).leadingTerm '' treeGroebnerSet T K =
      (MvPolynomial.squarefreeMonomial K) ''
        ((fun g ↦ ((lssOrder V).degree g).support) '' treeGroebnerSet T K) by
    ext x; simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor <;> rintro ⟨g, hg, rfl⟩ <;> exact ⟨g, hg, by simp [hsf g hg]⟩]
  exact MvPolynomial.isSquarefreeMonomialIdeal_span_image _

/-- **Theorem 2.1 (radicality of `lssTwoIdeal`)**: For any tree `T` and any field `K`,
`lssTwoIdeal T K` is a radical ideal. -/
theorem isRadical_lssTwoIdeal {V : Type*} {T : SimpleGraph V} (K : Type*) [Field K]
    (hT : T.IsTree) : (lssTwoIdeal T K).IsRadical := by
  obtain ⟨_, _⟩ := exists_wellFoundedGT V
  exact MonomialOrder.isRadical_of_isSquarefreeMonomialIdeal_initialIdeal
    (isSquarefreeMonomialIdeal_initialIdeal_lssTwoIdeal K hT)

/-- **Theorem 2.1 (radicality of `lssIdeal T K 2`)**: For any tree `T` and any field `K`,
`lssIdeal T K 2` is a radical ideal. -/
theorem isRadical_lssIdeal_two {V : Type*} {T : SimpleGraph V} (K : Type*) [Field K]
    (hT : T.IsTree) : (lssIdeal T K 2).IsRadical := by
  let e := lssTwoRingEquiv V K
  have hmap : lssIdeal T K 2 = (lssTwoIdeal T K).comap
      (e : MvPolynomial (V × Fin 2) K →+* MvPolynomial (V ⊕ V) K) := by
    rw [← map_lssIdeal_two_eq_lssTwoIdeal T K]
    ext f; simp only [Ideal.mem_comap, RingHom.coe_coe]
    refine ⟨fun hf ↦ Ideal.mem_map_of_mem _ hf, fun hf ↦ ?_⟩
    have hle : Ideal.map (e : MvPolynomial (V × Fin 2) K →+* MvPolynomial (V ⊕ V) K)
        (lssIdeal T K 2) ≤ (lssIdeal T K 2).comap
          (e.symm : MvPolynomial (V ⊕ V) K →+* MvPolynomial (V × Fin 2) K) :=
      Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by simpa [Ideal.mem_comap] using hx
    simpa using hle hf
  rw [hmap]
  exact (isRadical_lssTwoIdeal K hT).comap _

end Theorem21AndRadicality

end Papers.arxiv_2305_18587
