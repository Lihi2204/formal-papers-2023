module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Féray, Kelvin Rivera-Lopez, "The
   permuton limit of random recursive separable permutations", arXiv:2306.04278,
   https://arxiv.org/abs/2306.04278. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04278.Defs
public import Papers.arxiv_2306_04278.GlivenkoCantelli
public import Papers.arxiv_2306_04278.RandomOrder

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.Probability.Independence.InfinitePi

/-!
# Permutations `λ_n` and the Markov Representation `σ^{(n),p}`

This module formalizes Section 3.5 (Equations (3)–(4), Proposition 3.8, and Proposition 3.9) of
Valentin Féray and Kelvin Rivera-Lopez, *The permuton limit of random recursive separable
permutations* (`arXiv:2306.04278`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.04278».permOfRel_spec`,
  `Papers.«arxiv-2306.04278».permOfRel_perm_lt_iff`,
  `Papers.«arxiv-2306.04278».val_permOfRel`,
  `Papers.«arxiv-2306.04278».val_permOfRel_add_one`,
  `Papers.«arxiv-2306.04278».permOfRel_subperm`: Equations (3)–(4) and pattern restriction on
  `permOfRel`.
* `Papers.«arxiv-2306.04278».recRank`, `Papers.«arxiv-2306.04278».recLambda_succ_eq_inflate`:
  rank `R_n` and Proposition 3.8 (recursive inflation identity for `λ_n`).
* `Papers.«arxiv-2306.04278».toMarkov`, `Papers.«arxiv-2306.04278».map_recRank_infinitePi`,
  `Papers.«arxiv-2306.04278».map_toMarkov_recProbMeasure`,
  `Papers.«arxiv-2306.04278».map_recLambdaPath_recProbMeasure`,
  `Papers.«arxiv-2306.04278».map_recLambda_recProbMeasure`:
  Proposition 3.9 (distribution equality `(λ_n) =^d (σ^{(n),p})`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2306_04278

/-! ### 1. Equations (3)–(4) and Pattern Restriction on `permOfRel` -/

private lemma perm_eq_of_orderIso {p q : PatternPerm} (hsz : p.size = q.size)
    (hiso : ∀ a b : Fin p.size,
      p.perm a < p.perm b ↔ q.perm (a.cast hsz) < q.perm (b.cast hsz)) : p = q := by
  refine PatternPerm.eq_of_size_eq hsz fun i ↦ ?_
  let r : Equiv.Perm (Fin p.size) :=
    (Fin.castOrderIso hsz).toEquiv.trans (q.perm.trans (Fin.castOrderIso hsz.symm).toEquiv)
  exact congrArg Fin.val (congrFun (congrArg DFunLike.coe
    (IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm (p := p.perm) (q := r) hiso)) i)

private lemma perm_lt_iff_of_eq {P Q : PatternPerm} (h : P = Q) (x y : Fin P.size) :
    P.perm x < P.perm y ↔
      Q.perm (x.cast (congrArg PatternPerm.size h)) <
        Q.perm (y.cast (congrArg PatternPerm.size h)) := by subst h; rfl

private lemma val_perm_of_eq {P Q : PatternPerm} (h : P = Q) (k : Fin P.size) :
    (P.perm k).val = (Q.perm (k.cast (congrArg PatternPerm.size h))).val := by subst h; rfl

private lemma orderEmbOfFin_eq_of_eq {S T : Finset ℝ} (h : S = T) {m n : ℕ}
    (hS : S.card = m) (hT : T.card = n) (hmn : m = n) (i : Fin m) :
    S.orderEmbOfFin hS i = T.orderEmbOfFin hT (i.cast hmn) := by subst h; cases hmn; rfl

private lemma rank_lt_iff_of_strictOrder {S : Finset ℝ} {R : ℝ → ℝ → Prop} [DecidableRel R]
    (hirrefl : ∀ x ∈ S, ¬ R x x)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R y z → R x z)
    (htot : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y ∨ R y x) (i j : Fin S.card) :
    (Finset.univ.filter fun k : Fin S.card ↦
        R (S.orderEmbOfFin rfl k) (S.orderEmbOfFin rfl i)).card <
      (Finset.univ.filter fun k : Fin S.card ↦
        R (S.orderEmbOfFin rfl k) (S.orderEmbOfFin rfl j)).card ↔
      R (S.orderEmbOfFin rfl i) (S.orderEmbOfFin rfl j) := by
  let e := S.orderEmbOfFin rfl
  let rk (a : Fin S.card) := (Finset.univ.filter fun k : Fin S.card ↦ R (e k) (e a)).card
  have himp : ∀ a b : Fin S.card, R (e a) (e b) → rk a < rk b := fun a b hab ↦ by
    refine Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun h ↦ ?_⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrans (e k)
        (Finset.orderEmbOfFin_mem S rfl k) (e a) (Finset.orderEmbOfFin_mem S rfl a)
        (e b) (Finset.orderEmbOfFin_mem S rfl b) (Finset.mem_filter.mp hk).2 hab⟩
    · have ha : a ∈ Finset.univ.filter fun k : Fin S.card ↦ R (e k) (e a) :=
        h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      exact hirrefl (e a) (Finset.orderEmbOfFin_mem S rfl a) (Finset.mem_filter.mp ha).2
  refine ⟨fun hlt ↦ ?_, himp i j⟩
  have hne : e i ≠ e j := fun h ↦ lt_irrefl _ (e.injective h ▸ hlt)
  exact (htot _ (Finset.orderEmbOfFin_mem S rfl i) _ (Finset.orderEmbOfFin_mem S rfl j)
    hne).resolve_right fun h ↦ (himp j i h).not_gt hlt

/-- **Rank specification (Equation (3))**: when `R` is a strict total order on `S : Finset ℝ`,
the rank count `k ↦ #{j | R (e j) (e k)}` is injective, takes values `< S.card`, and is
order-isomorphic to `R` along `e := S.orderEmbOfFin rfl`. -/
theorem permOfRel_spec (S : Finset ℝ) (hS : S.Nonempty) (R : ℝ → ℝ → Prop) [DecidableRel R]
    (hirrefl : ∀ x ∈ S, ¬ R x x)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R y z → R x z)
    (htot : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y ∨ R y x) :
    let e := S.orderEmbOfFin rfl
    let rank : Fin S.card → ℕ :=
      fun i ↦ (Finset.univ.filter fun j : Fin S.card ↦ R (e j) (e i)).card
    Function.Injective rank ∧
      (∀ i : Fin S.card, rank i < S.card) ∧
      (∀ i j : Fin S.card, rank i < rank j ↔ R (e i) (e j)) := by
  let e := S.orderEmbOfFin rfl
  let rank (i : Fin S.card) := (Finset.univ.filter fun j : Fin S.card ↦ R (e j) (e i)).card
  have hlt := rank_lt_iff_of_strictOrder hirrefl htrans htot
  refine ⟨fun i j heq ↦ by_contra fun hij ↦ ?_, fun i ↦ ?_, hlt⟩
  · rcases htot (e i) (Finset.orderEmbOfFin_mem S rfl i)
        (e j) (Finset.orderEmbOfFin_mem S rfl j) (fun h ↦ hij (e.injective h)) with h | h
    · exact ((hlt i j).mpr h).ne heq
    · exact ((hlt j i).mpr h).ne heq.symm
  · have hsub : Finset.univ.filter (fun j : Fin S.card ↦ R (e j) (e i)) ⊆
        Finset.univ.erase i := fun j hj ↦ Finset.mem_erase.mpr ⟨fun he ↦ by
      subst he; exact hirrefl _ (Finset.orderEmbOfFin_mem S rfl j) (Finset.mem_filter.mp hj).2,
      Finset.mem_univ _⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hc
    have := Finset.card_pos.mpr hS
    change rank i ≤ S.card - 1 at hc
    change rank i < S.card
    omega

private lemma permOfRel_eq_ofTuple (S : Finset ℝ) (hS : S.Nonempty) (R : ℝ → ℝ → Prop)
    (hirrefl : ∀ x ∈ S, ¬ R x x)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R y z → R x z)
    (htot : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y ∨ R y x) :
    let := Classical.decRel R
    let rank (i : Fin S.card) :=
      (Finset.univ.filter fun j : Fin S.card ↦ R (S.orderEmbOfFin rfl j)
        (S.orderEmbOfFin rfl i)).card
    permOfRel S hS R = PatternPerm.ofTuple (Finset.card_pos.mpr hS) rank
      (permOfRel_spec S hS R hirrefl htrans htot).1 := by
  classical
  rw [permOfRel_def]
  exact dite_eq_left (permOfRel_spec S hS R hirrefl htrans htot).1

/-- **Equation (3)**: for a strict total order `R` on a nonempty `S : Finset ℝ`,
`(permOfRel S hS R).perm i < (permOfRel S hS R).perm j ↔ R (e i) (e j)`. -/
theorem permOfRel_perm_lt_iff (S : Finset ℝ) (hS : S.Nonempty) (R : ℝ → ℝ → Prop)
    (hirrefl : ∀ x ∈ S, ¬ R x x)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R y z → R x z)
    (htot : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y ∨ R y x)
    (i j : Fin (permOfRel S hS R).size) :
    (permOfRel S hS R).perm i < (permOfRel S hS R).perm j ↔
      R (S.orderEmbOfFin rfl (i.cast (size_permOfRel S hS R)))
        (S.orderEmbOfFin rfl (j.cast (size_permOfRel S hS R))) := by
  classical
  have hperm := permOfRel_eq_ofTuple S hS R hirrefl htrans htot
  rw [perm_lt_iff_of_eq hperm i j]
  exact (PatternPerm.isOrderIsomorphic_ofTuple (Finset.card_pos.mpr hS) _ _ _ _).trans
    ((permOfRel_spec S hS R hirrefl htrans htot).2.2 _ _)

/-- Zero-based formula for `(permOfRel S hS R).perm k`. -/
theorem val_permOfRel (S : Finset ℝ) (hS : S.Nonempty) (R : ℝ → ℝ → Prop) [DecidableRel R]
    (hirrefl : ∀ x ∈ S, ¬ R x x)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R y z → R x z)
    (htot : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y ∨ R y x)
    (k : Fin (permOfRel S hS R).size) :
    ((permOfRel S hS R).perm k).val =
      (S.filter fun x ↦ R x (S.orderEmbOfFin rfl (k.cast (size_permOfRel S hS R)))).card := by
  suffices h : ((permOfRel S hS R).perm k).val =
      (@Finset.filter _ (fun x ↦ R x (S.orderEmbOfFin rfl (k.cast (size_permOfRel S hS R))))
        (fun x ↦ Classical.decRel R x _) S).card by
    exact h.trans (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))
  let := Classical.decRel R
  have hperm := permOfRel_eq_ofTuple S hS R hirrefl htrans htot
  obtain ⟨hinj, hlt_card, _⟩ := permOfRel_spec S hS R hirrefl htrans htot
  let e := S.orderEmbOfFin rfl
  let rank (a : Fin S.card) := (Finset.univ.filter fun b : Fin S.card ↦ R (e b) (e a)).card
  let f : Fin S.card → Fin S.card := fun a ↦ ⟨rank a, hlt_card a⟩
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun a b h ↦ hinj (congrArg Fin.val h), rfl⟩
  have hof : (PatternPerm.ofTuple (Finset.card_pos.mpr hS) rank hinj).perm =
      Equiv.ofBijective f hf_bij :=
    IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun a b ↦
      (PatternPerm.isOrderIsomorphic_ofTuple (Finset.card_pos.mpr hS) rank hinj a b).trans
        (Iff.symm Fin.lt_def)
  have h1 := congrArg Fin.val
    (congrFun (congrArg DFunLike.coe hof) (k.cast (congrArg PatternPerm.size hperm)))
  rw [val_perm_of_eq hperm k, h1]
  change (Finset.univ.filter fun j : Fin S.card ↦
    R (e j) (e (k.cast (size_permOfRel S hS R)))).card = _
  refine Finset.card_bij (fun j _ ↦ e j)
    (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.orderEmbOfFin_mem S rfl j, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ e.injective h) fun x hx ↦ ?_
  obtain ⟨hxS, hxR⟩ := Finset.mem_filter.mp hx
  have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxS
  obtain ⟨j, hjx⟩ := hmem
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjx.symm ▸ hxR⟩, hjx⟩

/-- **Equation (4)**: for a strict total order `R` on a nonempty `S : Finset ℝ`,
`((permOfRel S hS R).perm k).val + 1 = 1 + #{x ∈ S | R x (e k)}`. -/
theorem val_permOfRel_add_one (S : Finset ℝ) (hS : S.Nonempty) (R : ℝ → ℝ → Prop) [DecidableRel R]
    (hirrefl : ∀ x ∈ S, ¬ R x x)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R y z → R x z)
    (htot : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y ∨ R y x)
    (k : Fin (permOfRel S hS R).size) :
    ((permOfRel S hS R).perm k).val + 1 =
      1 + (S.filter fun x ↦ R x (S.orderEmbOfFin rfl (k.cast (size_permOfRel S hS R)))).card := by
  rw [val_permOfRel S hS R hirrefl htrans htot k, add_comm]

private lemma orderEmbOfFin_image_enumFinset {n : ℕ} {S : Finset ℝ} {J : Finset (Fin n)}
    (hn : S.card = n) (a : Fin (J.image (fun i ↦ S.orderEmbOfFin hn i)).card) :
    (J.image (fun i ↦ S.orderEmbOfFin hn i)).orderEmbOfFin rfl a =
      S.orderEmbOfFin hn (PatternPerm.enumFinset J
        (a.cast (Finset.card_image_of_injective J (S.orderEmbOfFin hn).injective))) := by
  let T := J.image (fun i ↦ S.orderEmbOfFin hn i)
  have hcard : T.card = J.card :=
    Finset.card_image_of_injective J (S.orderEmbOfFin hn).injective
  let f : Fin T.card → Fin T.card := fun x ↦ (T.orderIsoOfFin rfl).symm
    ⟨S.orderEmbOfFin hn (PatternPerm.enumFinset J (x.cast hcard)),
      Finset.mem_image_of_mem _ (PatternPerm.enumFinset_mem J _)⟩
  have hf_mono : StrictMono f := fun x y hxy ↦ (T.orderIsoOfFin rfl).symm.strictMono
    (show S.orderEmbOfFin hn (PatternPerm.enumFinset J (x.cast hcard)) <
      S.orderEmbOfFin hn (PatternPerm.enumFinset J (y.cast hcard)) from
      (S.orderEmbOfFin hn).strictMono ((PatternPerm.enumFinset J).strictMono hxy))
  simpa [f] using (congrArg (fun u : Fin T.card ↦ ((T.orderIsoOfFin rfl u : T) : ℝ))
    (congrFun hf_mono.eq_id a)).symm

/-- **Pattern restriction on `permOfRel`**: for a strict total order `R` on `S : Finset ℝ`,
taking the subpermutation on a nonempty position subset `J` yields `permOfRel T hT R` where `T` is
the corresponding subset of `S`. -/
theorem permOfRel_subperm (S : Finset ℝ) (hS : S.Nonempty) (R : ℝ → ℝ → Prop)
    (hirrefl : ∀ x ∈ S, ¬ R x x)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R y z → R x z)
    (htot : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y ∨ R y x)
    (J : Finset (Fin (permOfRel S hS R).size)) (hJ : J.Nonempty) :
    let T := J.image (fun i ↦ S.orderEmbOfFin rfl (i.cast (size_permOfRel S hS R)))
    (permOfRel S hS R).subperm J hJ = permOfRel T (hJ.image _) R := by
  classical
  intro T
  have hTS : T ⊆ S := fun _ hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩; exact Finset.orderEmbOfFin_mem S rfl _
  have hT_card : T.card = J.card := Finset.card_image_of_injective J fun a b hab ↦
    Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val ((S.orderEmbOfFin rfl).injective hab))
  have hsz : ((permOfRel S hS R).subperm J hJ).size = (permOfRel T (hJ.image _) R).size := by
    rw [PatternPerm.size_subperm, size_permOfRel T, hT_card]
  refine perm_eq_of_orderIso hsz fun a b ↦ ?_
  rw [PatternPerm.isOrderIsomorphic_subperm _ J hJ a b,
    permOfRel_perm_lt_iff S hS R hirrefl htrans htot,
    permOfRel_perm_lt_iff T (hJ.image _) R (fun _ hx ↦ hirrefl _ (hTS hx))
      (fun _ hx _ hy _ hz ↦ htrans _ (hTS hx) _ (hTS hy) _ (hTS hz))
      (fun _ hx _ hy ↦ htot _ (hTS hx) _ (hTS hy))]
  let K := J.image (Fin.cast (size_permOfRel S hS R))
  have hT' : T = K.image (S.orderEmbOfFin rfl) := by ext x; simp [T, K]
  have hcard_J : K.card = J.card := Finset.card_image_of_injective J (Fin.cast_injective _)
  have hc : ∀ x : Fin ((permOfRel S hS R).subperm J hJ).size,
      T.orderEmbOfFin rfl ((x.cast hsz).cast (size_permOfRel T (hJ.image _) R)) =
      S.orderEmbOfFin rfl ((PatternPerm.enumFinset J x).cast (size_permOfRel S hS R)) := fun x ↦ by
    rw [orderEmbOfFin_eq_of_eq hT' rfl rfl (by rw [hT']),
      orderEmbOfFin_image_enumFinset (S := S) (J := K) rfl]
    congr 1
    let iso := K.orderIsoOfFin hcard_J
    have hg : StrictMono (fun a : Fin J.card ↦
        iso.symm ⟨PatternPerm.enumFinset K (a.cast hcard_J.symm),
          PatternPerm.enumFinset_mem K _⟩) := fun a b hab ↦
      iso.symm.strictMono (show (⟨PatternPerm.enumFinset K _, _⟩ : K) <
        ⟨PatternPerm.enumFinset K _, _⟩ from (PatternPerm.enumFinset K).strictMono hab)
    have hh : StrictMono (fun a : Fin J.card ↦
        iso.symm ⟨(PatternPerm.enumFinset J a).cast (size_permOfRel S hS R),
          Finset.mem_image_of_mem _ (PatternPerm.enumFinset_mem J a)⟩) := fun a b hab ↦
      iso.symm.strictMono (show (⟨(PatternPerm.enumFinset J a).cast _, _⟩ : K) <
        ⟨(PatternPerm.enumFinset J b).cast _, _⟩ from (PatternPerm.enumFinset J).strictMono hab)
    let x' : Fin J.card := x.cast (PatternPerm.size_subperm _ J hJ)
    have hval := congrArg (fun v : K ↦ (v : Fin S.card))
      (iso.symm.injective ((congrFun hg.eq_id x').trans (congrFun hh.eq_id x').symm))
    have hcast :
        (((x.cast hsz).cast (size_permOfRel T (hJ.image _) R)).cast
          (by rw [hT'])).cast
            (Finset.card_image_of_injective K (S.orderEmbOfFin rfl).injective) =
        x'.cast hcard_J.symm := Fin.ext rfl
    rw [hcast]
    exact hval
  rw [hc a, hc b]

private lemma uVal_injOn_range {u : ℕ → ℝ} {n : ℕ}
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ n → u j ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective (fun j : Fin n ↦ u (j.val + 1))) :
    Set.InjOn (uVal u) (Finset.range (n + 1)) := by
  intro a ha b hb hab
  rw [Finset.coe_range, Set.mem_Iio] at ha hb
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos <;>
    rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · rfl
  · rw [uVal_zero, uVal_of_pos u hb_pos] at hab
    exact absurd hab.symm (hu b hb_pos (by omega)).1.ne'
  · rw [uVal_of_pos u ha_pos, uVal_zero] at hab
    exact absurd hab (hu a ha_pos (by omega)).1.ne'
  · rw [uVal_of_pos u ha_pos, uVal_of_pos u hb_pos] at hab
    have hfin := hinj (a₁ := ⟨a - 1, by omega⟩) (a₂ := ⟨b - 1, by omega⟩)
      (by simpa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega] using hab)
    have hv := congrArg Fin.val hfin; dsimp at hv; omega

private lemma recFirstIdx_uVal_le {u : ℕ → ℝ} {m a b : ℕ}
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ m → u j ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ≤ m) (hb : b ≤ m) (hne : uVal u a ≠ uVal u b) :
    recFirstIdx u (uVal u a) (uVal u b) ≤ (max a b : ℕ) := by
  wlog hlt : uVal u a < uVal u b generalizing a b
  · rw [recFirstIdx_comm, max_comm]
    exact this hb ha hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ by
    subst hb0; rw [uVal_zero] at hlt
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · exact lt_irrefl _ (by rwa [uVal_zero] at hlt)
    · rw [uVal_of_pos u ha_pos] at hlt; linarith [(hu a ha_pos ha).1]
  have hmem : u b ∈ recInterval (uVal u a) (uVal u b) := by
    rw [recInterval_def, Set.mem_Ioc, min_eq_left hlt.le, max_eq_right hlt.le,
      uVal_of_pos u hb_pos]
    exact ⟨by rwa [uVal_of_pos u hb_pos] at hlt, le_rfl⟩
  exact (recFirstIdx_le_of_mem u hb_pos hmem).trans (Nat.cast_le.mpr (le_max_right a b))

private lemma recRel_total_on_image_uVal {u : ℕ → ℝ} (s : ℕ → Bool) {n : ℕ}
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ n → u j ∈ Set.Ioo (0 : ℝ) 1) :
    let S := (Finset.range (n + 1)).image (uVal u)
    (∀ x ∈ S, ¬ recRel u s x x) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, recRel u s x y → recRel u s y z → recRel u s x z) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → recRel u s x y ∨ recRel u s y x) := by
  refine ⟨fun x _ ↦ recRel_irrefl u s x, fun _ _ _ _ _ _ ↦ recRel_trans u s, fun x hx y hy hxy ↦ ?_⟩
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
  rw [Finset.mem_range] at ha hb
  have mem_Icc : ∀ j ≤ n, uVal u j ∈ Set.Icc (0 : ℝ) 1 := fun j hj ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · rw [uVal_zero]; exact ⟨le_rfl, zero_le_one⟩
    · rw [uVal_of_pos u hj_pos]; exact Set.Ioo_subset_Icc_self (hu j hj_pos hj)
  exact recRel_total_of_recFirstIdx_lt_top s (mem_Icc a (by omega)) (mem_Icc b (by omega))
    ((recFirstIdx_uVal_le hu (by omega) (by omega) hxy).trans_lt
      (ENat.natCast_lt_top (max a b)))

/-- Size of `recLambda u s (n + 1)` under finite distinctness in `(0, 1)`. -/
theorem size_recLambda {u : ℕ → ℝ} (s : ℕ → Bool) {n : ℕ}
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ n → u j ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective (fun j : Fin n ↦ u (j.val + 1))) :
    (recLambda u s (n + 1)).size = n + 1 := by
  rw [recLambda_def, dite_eq_left (Nat.succ_pos n)]
  have hS : ((Finset.range (n + 1)).image (uVal u)).Nonempty :=
    ⟨uVal u 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_pos n))⟩
  rw [dite_eq_left hS, size_permOfRel, Finset.card_image_of_injOn (uVal_injOn_range hu hinj),
    Finset.card_range]

/-- Size of `recLambda u s (n + 1)` on `goodEvent`. -/
theorem size_recLambda_of_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent) (s : ℕ → Bool) (n : ℕ) :
    (recLambda u s (n + 1)).size = n + 1 :=
  size_recLambda s (fun _ hj _ ↦ goodEvent_mem_Ioo hu hj)
    (fun _ _ h ↦ Fin.ext (by have := goodEvent_injective hu h; omega))

/-! ### 2. Rank `recRank` and Proposition 3.8 -/

/-- The 0-based rank `R_n - 1` of `U_{n + 1}` among `{U_1, ..., U_n}` (equaling the 0-based index
in `{U_0 = 0, U_1, ..., U_n}` of the largest point strictly below `U_{n + 1}`). -/
def recRank (u : ℕ → ℝ) (n : ℕ) : Fin (n + 1) :=
  ⟨((Finset.Icc 1 n).filter fun j ↦ u j < u (n + 1)).card, by
    have hle : ((Finset.Icc 1 n).filter fun j ↦ u j < u (n + 1)).card ≤ (Finset.Icc 1 n).card :=
      Finset.card_filter_le _ _
    rw [Nat.card_Icc] at hle
    omega⟩

theorem recRank_eq_card_lt (u : ℕ → ℝ) (n : ℕ) :
    (recRank u n).val = ((Finset.Icc 1 n).filter fun j ↦ u j < u (n + 1)).card := by
  rfl

@[simp]
theorem recRank_zero (u : ℕ → ℝ) : recRank u 0 = 0 := by
  ext; rw [recRank_eq_card_lt]; simp

private lemma recFirstIdx_eq_of_lt' {u : ℕ → ℝ} {x y z : ℝ}
    (hlt : recFirstIdx u x y < recFirstIdx u y z) : recFirstIdx u x z = recFirstIdx u x y := by
  rcases recFirstIdx_triple u x y z with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact absurd (h2.trans_lt hlt) (lt_irrefl _)
  · exact h1.symm
  · exact absurd h1 hlt.ne

private lemma uWithEnds_mem_Icc_fin {u : ℕ → ℝ} {n : ℕ}
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ n → u j ∈ Set.Ioo (0 : ℝ) 1) (i : Fin (n + 2)) :
    uWithEnds u n i ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h0 : i.val = 0
  · rw [show i = 0 from Fin.ext h0, uWithEnds_zero]; exact ⟨le_rfl, zero_le_one⟩
  · by_cases hk : i.val ≤ n
    · rw [show i = ⟨i.val, i.isLt⟩ from rfl, uWithEnds_mid u n (Nat.pos_of_ne_zero h0) hk]
      exact Set.Ioo_subset_Icc_self (hu i.val (Nat.pos_of_ne_zero h0) hk)
    · rw [show i = Fin.last (n + 1) from Fin.ext (by rw [Fin.val_last]; omega), uWithEnds_last]
      exact ⟨zero_le_one, le_rfl⟩

private lemma uWithEnds_inj_fin {u : ℕ → ℝ} {n : ℕ}
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ n → u j ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective (fun j : Fin n ↦ u (j.val + 1))) :
    Function.Injective (uWithEnds u n) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · rfl
    · exact (this hij.symm hgt).symm
  have hi_le : i.val ≤ n := Nat.lt_succ_iff.mp (lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp j.isLt))
  by_cases h0 : i.val = 0
  · rw [show i = 0 from Fin.ext h0, uWithEnds_zero] at hij
    by_cases hj : j.val ≤ n
    · rw [show j = ⟨j.val, j.isLt⟩ from rfl, uWithEnds_mid u n (by omega) hj] at hij
      exact absurd hij.symm (hu j.val (by omega) hj).1.ne'
    · rw [show j = Fin.last (n + 1) from Fin.ext (by rw [Fin.val_last]; omega),
        uWithEnds_last] at hij
      exact absurd hij zero_ne_one
  · rw [show i = ⟨i.val, i.isLt⟩ from rfl, uWithEnds_mid u n (by omega) hi_le] at hij
    by_cases hj : j.val ≤ n
    · rw [show j = ⟨j.val, j.isLt⟩ from rfl, uWithEnds_mid u n (by omega) hj] at hij
      have := congrArg Fin.val (hinj (a₁ := ⟨i.val - 1, by omega⟩) (a₂ := ⟨j.val - 1, by omega⟩)
        (by simpa [show i.val - 1 + 1 = i.val by omega,
          show j.val - 1 + 1 = j.val by omega] using hij))
      exact Fin.ext (by dsimp at this; omega)
    · rw [show j = Fin.last (n + 1) from Fin.ext (by rw [Fin.val_last]; omega),
        uWithEnds_last] at hij
      exact absurd hij (hu i.val (by omega) hi_le).2.ne

private lemma strictMono_uOrderStat_fin {u : ℕ → ℝ} {n : ℕ}
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ n → u j ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective (fun j : Fin n ↦ u (j.val + 1))) :
    StrictMono (uOrderStat u n) := fun _ _ hab ↦
  lt_of_le_of_ne (monotone_uOrderStat u n hab.le) fun heq ↦
    hab.ne ((Tuple.sort (uWithEnds u n)).injective
      (uWithEnds_inj_fin hu hinj (by simpa [uOrderStat_def] using heq)))

private lemma uOrderStat_last_fin {u : ℕ → ℝ} {n : ℕ}
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ n → u j ∈ Set.Ioo (0 : ℝ) 1) :
    uOrderStat u n (Fin.last (n + 1)) = 1 := by
  obtain ⟨k, hk⟩ := (Tuple.sort (uWithEnds u n)).surjective (Fin.last (n + 1))
  have h1 : uOrderStat u n k = 1 := by rw [uOrderStat_def, hk, uWithEnds_last]
  exact le_antisymm (by rw [uOrderStat_def]; exact (uWithEnds_mem_Icc_fin hu _).2)
    (h1.symm.trans_le (monotone_uOrderStat u n (Fin.le_last k)))

private lemma uWithEnds_lt_one_of_ne_last {u : ℕ → ℝ} {n : ℕ}
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ n → u j ∈ Set.Ioo (0 : ℝ) 1) {k : Fin (n + 2)}
    (hk : k ≠ Fin.last (n + 1)) : uWithEnds u n k < 1 := by
  by_cases h0 : k.val = 0
  · rw [show k = 0 from Fin.ext h0, uWithEnds_zero]; exact zero_lt_one
  · have hkn : k.val ≤ n := by
      have := k.isLt
      have : k.val ≠ n + 1 := fun h ↦ hk (Fin.ext (by rw [Fin.val_last]; exact h))
      omega
    rw [show k = ⟨k.val, k.isLt⟩ from rfl, uWithEnds_mid u n (Nat.pos_of_ne_zero h0) hkn]
    exact (hu k.val (Nat.pos_of_ne_zero h0) hkn).2

private lemma orderEmbOfFin_image_uVal_eq_uOrderStat {u : ℕ → ℝ} {n : ℕ}
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ n → u j ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective (fun j : Fin n ↦ u (j.val + 1)))
    (hcard : ((Finset.range (n + 1)).image (uVal u)).card = n + 1) (i : Fin (n + 1)) :
    ((Finset.range (n + 1)).image (uVal u)).orderEmbOfFin hcard i =
      uOrderStat u n i.castSucc := by
  let S := (Finset.range (n + 1)).image (uVal u)
  let e := Tuple.sort (uWithEnds u n)
  have he_last : e (Fin.last (n + 1)) = Fin.last (n + 1) := by_contra fun hne ↦ by
    have hval := uOrderStat_last_fin hu
    rw [uOrderStat_def] at hval
    exact (uWithEnds_lt_one_of_ne_last hu hne).ne hval
  have hmem_S : ∀ j : Fin (n + 1), uOrderStat u n j.castSucc ∈ S := fun j ↦ by
    rw [uOrderStat_def]
    have hne : e j.castSucc ≠ Fin.last (n + 1) :=
      he_last ▸ e.injective.ne (Fin.castSucc_lt_last j).ne
    have hlt : (e j.castSucc).val < n + 1 := by
      have := (e j.castSucc).isLt
      have : (e j.castSucc).val ≠ n + 1 := fun h ↦ hne (Fin.ext (by rw [Fin.val_last]; exact h))
      omega
    rcases Nat.eq_zero_or_pos (e j.castSucc).val with hj0 | hj_pos
    · rw [show e j.castSucc = 0 from Fin.ext hj0, uWithEnds_zero]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), uVal_zero u⟩
    · rw [show e j.castSucc = ⟨(e j.castSucc).val, (e j.castSucc).isLt⟩ from rfl,
        uWithEnds_mid u n hj_pos (by omega)]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hlt, uVal_of_pos u hj_pos⟩
  let iso := S.orderIsoOfFin hcard
  let f : Fin (n + 1) → Fin (n + 1) := fun j ↦ iso.symm ⟨uOrderStat u n j.castSucc, hmem_S j⟩
  have hf_mono : StrictMono f := fun a b hab ↦
    iso.symm.strictMono (show (⟨uOrderStat u n a.castSucc, _⟩ : S) <
      ⟨uOrderStat u n b.castSucc, _⟩ from strictMono_uOrderStat_fin hu hinj hab)
  simpa [iso, f] using (congrArg (fun v : S ↦ (v : ℝ))
    (congrArg iso (congrFun hf_mono.eq_id i))).symm

private lemma mem_iff_val_lt_of_downward {N : ℕ} {B : Finset (Fin N)}
    (hd : ∀ a b : Fin N, a ≤ b → b ∈ B → a ∈ B) (i : Fin N) : i ∈ B ↔ i.val < B.card :=
  ⟨fun hi ↦ by
    have hc := Finset.card_le_card (fun x hx ↦ hd x i (Finset.mem_Iic.mp hx) hi : Finset.Iic i ⊆ B)
    rw [Fin.card_Iic] at hc; omega,
  fun hlt ↦ by_contra fun hni ↦ by
    have hc := Finset.card_le_card (fun x hx ↦
      Finset.mem_Iio.mpr (lt_of_not_ge fun hge ↦ hni (hd i x hge hx)) : B ⊆ Finset.Iio i)
    rw [Fin.card_Iio] at hc; omega⟩

private lemma uOrderStat_mem_S_and_lt {u : ℕ → ℝ} {n : ℕ}
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → u j ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective (fun j : Fin (n + 1) ↦ u (j.val + 1))) :
    let r := recRank u n
    uOrderStat u n r.castSucc < u (n + 1) ∧ u (n + 1) < uOrderStat u n r.succ := by
  intro r
  have hu_n : ∀ j, 1 ≤ j → j ≤ n → u j ∈ Set.Ioo (0 : ℝ) 1 := fun j h1 hn ↦ hu j h1 (by omega)
  have hinj_n : Function.Injective (fun j : Fin n ↦ u (j.val + 1)) := fun a b h ↦
    Fin.ext (by simpa using congrArg Fin.val (hinj (a₁ := a.castSucc) (a₂ := b.castSucc) h))
  have hsm := strictMono_uOrderStat_fin hu_n hinj_n
  let B : Finset (Fin (n + 2)) :=
    Finset.univ.filter fun i : Fin (n + 2) ↦ uOrderStat u n i < u (n + 1)
  have hB_down : ∀ a b : Fin (n + 2), a ≤ b → b ∈ B → a ∈ B := fun a b hab hb ↦
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hsm.monotone hab).trans_lt (Finset.mem_filter.mp hb).2⟩
  have hB_card : B.card = r.val + 1 := by
    rw [Finset.card_filter]; simp only [uOrderStat_def]
    rw [Equiv.sum_comp (Tuple.sort (uWithEnds u n))
      (fun k : Fin (n + 2) ↦ if uWithEnds u n k < u (n + 1) then 1 else 0),
      Fin.sum_univ_succ, Fin.sum_univ_castSucc, uWithEnds_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd (hu (n + 1) (by omega) le_rfl).1 h,
      show (Fin.last n).succ = Fin.last (n + 1) from rfl, uWithEnds_last,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt (hu (n + 1) (by omega) le_rfl).2)]
    have hmid : (∑ j : Fin n, if uWithEnds u n j.castSucc.succ < u (n + 1) then 1 else 0) =
        r.val := by
      rw [recRank_eq_card_lt, Finset.card_filter]
      refine Finset.sum_bij (fun j _ ↦ j.val + 1)
        (fun _ _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun m hm ↦ ⟨⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩,
          Finset.mem_univ _, by dsimp; have := Finset.mem_Icc.mp hm; omega⟩)
        (fun j _ ↦ by
          rw [show j.castSucc.succ = ⟨j.val + 1, by omega⟩ from rfl,
            uWithEnds_mid u n (by omega) (by omega)])
    rw [hmid, add_zero, add_comm]
  have hlo : uOrderStat u n r.castSucc < u (n + 1) :=
    (Finset.mem_filter.mp ((mem_iff_val_lt_of_downward hB_down r.castSucc).mpr
      (by simp [hB_card]))).2
  have hnot : ¬ uOrderStat u n r.succ < u (n + 1) := fun hm ↦ by
    have := (mem_iff_val_lt_of_downward hB_down r.succ).mp
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    simp [hB_card] at this
  have hne : u (n + 1) ≠ uOrderStat u n r.succ := by
    rw [uOrderStat_def]; set k := Tuple.sort (uWithEnds u n) r.succ
    by_cases h0 : k.val = 0
    · rw [show k = 0 from Fin.ext h0, uWithEnds_zero]; exact (hu (n + 1) (by omega) le_rfl).1.ne'
    · by_cases hkn : k.val ≤ n
      · rw [show k = ⟨k.val, k.isLt⟩ from rfl, uWithEnds_mid u n (Nat.pos_of_ne_zero h0) hkn]
        intro heq
        have hv := congrArg Fin.val (hinj (a₁ := Fin.last n) (a₂ := ⟨k.val - 1, by omega⟩)
          (by simpa [show k.val - 1 + 1 = k.val by omega] using heq))
        rw [Fin.val_last] at hv; dsimp at hv; omega
      · rw [show k = Fin.last (n + 1) from Fin.ext (by rw [Fin.val_last]; omega), uWithEnds_last]
        exact (hu (n + 1) (by omega) le_rfl).2.ne
  exact ⟨hlo, lt_of_le_of_ne (le_of_not_gt hnot) hne⟩

private lemma orderEmbOfFin_succ_image_uVal {u : ℕ → ℝ} {n : ℕ}
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → u j ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective (fun j : Fin (n + 1) ↦ u (j.val + 1)))
    (hcard : ((Finset.range (n + 2)).image (uVal u)).card = n + 2) (k : Fin (n + 2)) :
    ((Finset.range (n + 2)).image (uVal u)).orderEmbOfFin hcard k =
      if k.val ≤ (recRank u n).val then
        uOrderStat u n ⟨k.val, by have := (recRank u n).isLt; omega⟩
      else if k.val = (recRank u n).val + 1 then u (n + 1)
      else uOrderStat u n ⟨k.val - 1, by have := k.isLt; omega⟩ := by
  let r := recRank u n
  have hu_n : ∀ j, 1 ≤ j → j ≤ n → u j ∈ Set.Ioo (0 : ℝ) 1 := fun j h1 hn ↦ hu j h1 (by omega)
  have hinj_n : Function.Injective (fun j : Fin n ↦ u (j.val + 1)) := fun a b h ↦
    Fin.ext (by simpa using congrArg Fin.val (hinj (a₁ := a.castSucc) (a₂ := b.castSucc) h))
  have hS_n : ((Finset.range (n + 1)).image (uVal u)).card = n + 1 := by
    rw [Finset.card_image_of_injOn (uVal_injOn_range hu_n hinj_n), Finset.card_range]
  let Sn := (Finset.range (n + 1)).image (uVal u)
  have ⟨hlo, hhi⟩ := uOrderStat_mem_S_and_lt hu hinj
  let g : Fin (n + 2) → ℝ := fun m ↦
    if m.val ≤ r.val then uOrderStat u n ⟨m.val, by have := r.isLt; omega⟩
    else if m.val = r.val + 1 then u (n + 1)
    else uOrderStat u n ⟨m.val - 1, by have := m.isLt; omega⟩
  have hg_mono : StrictMono g := fun a b hab ↦ by
    have hsm := strictMono_uOrderStat_fin hu_n hinj_n; dsimp [g]
    split_ifs with ha1 hb1 hb2 _ ha2
    · exact hsm hab
    · exact (hsm.monotone (Fin.le_def.mpr ha1)).trans_lt hlo
    · exact (hsm.monotone (Fin.le_def.mpr ha1)).trans_lt
        (hlo.trans (hhi.trans_le (hsm.monotone (Fin.le_def.mpr (by dsimp; omega)))))
    all_goals try omega
    · exact hhi.trans_le (hsm.monotone (Fin.le_def.mpr (by dsimp; omega)))
    · exact hsm (Fin.lt_def.mpr (by dsimp; omega))
  have hg_mem : ∀ m : Fin (n + 2), g m ∈ (Finset.range (n + 2)).image (uVal u) := fun m ↦ by
    have hsub : Sn ⊆ (Finset.range (n + 2)).image (uVal u) :=
      Finset.image_subset_image (Finset.range_mono (Nat.le_succ (n + 1)))
    have hstat (j : Fin (n + 1)) : uOrderStat u n j.castSucc ∈ Sn := by
      rw [← orderEmbOfFin_image_uVal_eq_uOrderStat hu_n hinj_n hS_n j]
      exact Finset.orderEmbOfFin_mem Sn hS_n j
    dsimp [g]; split_ifs
    · exact hsub (hstat ⟨m.val, by have := r.isLt; omega⟩)
    · exact Finset.mem_image.mpr ⟨n + 1, Finset.mem_range.mpr (Nat.lt_succ_self _),
        uVal_of_pos u (Nat.succ_pos n)⟩
    · exact hsub (hstat ⟨m.val - 1, by have := m.isLt; omega⟩)
  let S1 := (Finset.range (n + 2)).image (uVal u)
  let iso := S1.orderIsoOfFin hcard
  let f : Fin (n + 2) → Fin (n + 2) := fun m ↦ iso.symm ⟨g m, hg_mem m⟩
  have hf_mono : StrictMono f := fun _ _ hab ↦
    iso.symm.strictMono (show (⟨g _, _⟩ : S1) < ⟨g _, _⟩ from hg_mono hab)
  simpa [iso, f, g] using (congrArg (fun v : S1 ↦ (v : ℝ))
    (congrArg iso (congrFun hf_mono.eq_id k))).symm

private lemma orderEmbOfFin_cast_congr {S : Finset ℝ} {n : ℕ} (h₁ : S.card = S.card)
    (h₂ : S.card = n) {m : ℕ} (hm₁ : m = S.card) (hm₂ : m = n) (i : Fin m) :
    S.orderEmbOfFin h₁ (i.cast hm₁) = S.orderEmbOfFin h₂ (i.cast hm₂) := by cases h₂; rfl

private lemma recLambda_perm_lt_iff {u : ℕ → ℝ} (s : ℕ → Bool) {m : ℕ}
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ m → u j ∈ Set.Ioo (0 : ℝ) 1)
    (hcard : ((Finset.range (m + 1)).image (uVal u)).card = m + 1)
    (hsz : (recLambda u s (m + 1)).size = m + 1) (a b : Fin (recLambda u s (m + 1)).size) :
    (recLambda u s (m + 1)).perm a < (recLambda u s (m + 1)).perm b ↔
      recRel u s
        (((Finset.range (m + 1)).image (uVal u)).orderEmbOfFin hcard (a.cast hsz))
        (((Finset.range (m + 1)).image (uVal u)).orderEmbOfFin hcard (b.cast hsz)) := by
  classical
  let S := (Finset.range (m + 1)).image (uVal u)
  have hS : S.Nonempty := ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos m),
    uVal_zero u⟩⟩
  have hlam : recLambda u s (m + 1) = permOfRel S hS (recRel u s) := by
    rw [recLambda_def, dite_eq_left (Nat.succ_pos m), dite_eq_left hS]
  obtain ⟨hirr, htr, htot⟩ := recRel_total_on_image_uVal s hu
  rw [perm_lt_iff_of_eq hlam a b, permOfRel_perm_lt_iff S hS (recRel u s) hirr htr htot,
    orderEmbOfFin_cast_congr rfl hcard (size_permOfRel S hS _)
      (by rw [congrArg PatternPerm.size hlam] at hsz; exact hsz),
    orderEmbOfFin_cast_congr rfl hcard (size_permOfRel S hS _)
      (by rw [congrArg PatternPerm.size hlam] at hsz; exact hsz)]
  rfl

/-- **Proposition 3.8** (`recLambda` recursion): whenever `u 1, ..., u (n + 1) ∈ (0, 1)` are
distinct, `recLambda u s (n + 2)` is obtained from `recLambda u s (n + 1)` by inflating position
`recRank u n` with sign `s (n + 1)`. -/
theorem recLambda_succ_eq_inflate {u : ℕ → ℝ} (s : ℕ → Bool) {n : ℕ}
    (hu : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → u j ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective (fun j : Fin (n + 1) ↦ u (j.val + 1))) :
    recLambda u s (n + 2) =
      (recLambda u s (n + 1)).inflate (s (n + 1))
        ((recRank u n).cast (size_recLambda s (fun j h1 hn ↦ hu j h1 (by omega))
          (fun a b h ↦ Fin.ext (by
            have := congrArg Fin.val (hinj (a₁ := a.castSucc) (a₂ := b.castSucc) h)
            simpa using this))).symm) := by
  classical
  have hu_n : ∀ j, 1 ≤ j → j ≤ n → u j ∈ Set.Ioo (0 : ℝ) 1 := fun j h1 hn ↦ hu j h1 (by omega)
  have hinj_n : Function.Injective (fun j : Fin n ↦ u (j.val + 1)) := fun a b h ↦
    Fin.ext (by simpa using congrArg Fin.val (hinj (a₁ := a.castSucc) (a₂ := b.castSucc) h))
  have hsz_n : (recLambda u s (n + 1)).size = n + 1 := size_recLambda s hu_n hinj_n
  have hsz_n1 : (recLambda u s (n + 2)).size = n + 2 := size_recLambda s hu hinj
  let r := recRank u n; let k : Fin (recLambda u s (n + 1)).size := r.cast hsz_n.symm
  rw [PatternPerm.eq_inflate_iff (recLambda u s (n + 1)) (s (n + 1)) k
    (hsz_n1.trans (congrArg (· + 1) hsz_n.symm))]
  let Sn := (Finset.range (n + 1)).image (uVal u)
  let Sn1 := (Finset.range (n + 2)).image (uVal u)
  have hSn1_card : Sn1.card = n + 2 := by
    rw [Finset.card_image_of_injOn (uVal_injOn_range hu hinj), Finset.card_range]
  have hSn_card : Sn.card = n + 1 := by
    rw [Finset.card_image_of_injOn (uVal_injOn_range hu_n hinj_n), Finset.card_range]
  have h_lt1 := recLambda_perm_lt_iff s hu hSn1_card hsz_n1
  have h_ltn (a b : Fin (recLambda u s (n + 1)).size) :
      (recLambda u s (n + 1)).perm a < (recLambda u s (n + 1)).perm b ↔
        recRel u s (uOrderStat u n (a.cast hsz_n).castSucc)
          (uOrderStat u n (b.cast hsz_n).castSucc) := by
    rw [recLambda_perm_lt_iff s hu_n hSn_card hsz_n,
      orderEmbOfFin_image_uVal_eq_uOrderStat hu_n hinj_n hSn_card,
      orderEmbOfFin_image_uVal_eq_uOrderStat hu_n hinj_n hSn_card]
  have h1lam : 1 < (recLambda u s (n + 2)).size := by rw [hsz_n1]; omega
  have hk_lt1 : k.val < (recLambda u s (n + 2)).size := by rw [hsz_n1]; have := r.isLt; omega
  have hk1_lt1 : k.val + 1 < (recLambda u s (n + 2)).size := by rw [hsz_n1]; have := r.isLt; omega
  have h_del_r1 : (recLambda u s (n + 2)).deletePos h1lam ⟨k.val + 1, hk1_lt1⟩ =
      recLambda u s (n + 1) := by
    have hszd : ((recLambda u s (n + 2)).deletePos h1lam ⟨k.val + 1, hk1_lt1⟩).size =
        (recLambda u s (n + 1)).size := by rw [PatternPerm.size_deletePos, hsz_n1, hsz_n]; rfl
    refine perm_eq_of_orderIso hszd fun a b ↦ ?_
    rw [PatternPerm.perm_deletePos_lt_iff, h_lt1, h_ltn]
    have hemp (x : Fin ((recLambda u s (n + 2)).deletePos h1lam ⟨k.val + 1, hk1_lt1⟩).size)
        (hlen : (if x.val < k.val + 1 then x.val else x.val + 1) < (recLambda u s (n + 2)).size) :
        Sn1.orderEmbOfFin hSn1_card
          ((⟨if x.val < k.val + 1 then x.val else x.val + 1, hlen⟩ :
            Fin (recLambda u s (n + 2)).size).cast hsz_n1) =
          uOrderStat u n ((x.cast hszd).cast hsz_n).castSucc := by
      have hx : x.val < n + 1 := Nat.lt_of_lt_of_eq x.isLt (hszd.trans hsz_n)
      rw [Fin.cast_mk, orderEmbOfFin_succ_image_uVal hu hinj hSn1_card]
      dsimp only [k, r] at *
      simp only [Fin.val_cast] at *
      split_ifs <;> try omega
      all_goals congr 1
    rw [hemp a _, hemp b _]
  have ⟨hlo, hhi⟩ := uOrderStat_mem_S_and_lt hu hinj
  have hfirst_r_r1 : recFirstIdx u (uOrderStat u n r.castSucc) (u (n + 1)) = n + 1 := by
    refine (recFirstIdx_eq_coe_iff u _ _ (n + 1)).mpr
      ⟨Nat.succ_pos n, ?_, fun m hm1 hmn hmem ↦ ?_⟩
    · rw [recInterval_def, Set.mem_Ioc, min_eq_left hlo.le, max_eq_right hlo.le]
      exact ⟨hlo, le_rfl⟩
    · rw [recInterval_def, Set.mem_Ioc, min_eq_left hlo.le, max_eq_right hlo.le] at hmem
      have hm_mem : u m ∈ Set.range (Sn.orderEmbOfFin hSn_card) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), uVal_of_pos u hm1⟩
      obtain ⟨idx, hidx⟩ := hm_mem
      have hidx_eq : uOrderStat u n idx.castSucc = u m := by
        rw [← orderEmbOfFin_image_uVal_eq_uOrderStat hu_n hinj_n hSn_card idx]; exact hidx
      have hsm := strictMono_uOrderStat_fin hu_n hinj_n
      rcases le_or_gt idx r with hir | hri
      · exact hmem.1.not_ge (hidx_eq ▸ hsm.monotone (Fin.castSucc_le_castSucc_iff.mpr hir))
      · exact hmem.2.not_gt
          (hhi.trans_le (hidx_eq ▸ hsm.monotone (Fin.succ_le_castSucc_iff.mpr hri)))
  have h_del_r : (recLambda u s (n + 2)).deletePos h1lam ⟨k.val, hk_lt1⟩ =
      recLambda u s (n + 1) := by
    have hszd : ((recLambda u s (n + 2)).deletePos h1lam ⟨k.val, hk_lt1⟩).size =
        (recLambda u s (n + 1)).size := by rw [PatternPerm.size_deletePos, hsz_n1, hsz_n]; rfl
    have hrel_swap : ∀ x ∈ Sn, x ≠ uOrderStat u n r.castSucc →
        (recRel u s x (u (n + 1)) ↔ recRel u s x (uOrderStat u n r.castSucc)) ∧
        (recRel u s (u (n + 1)) x ↔ recRel u s (uOrderStat u n r.castSucc) x) := by
      intro x hxS hxne
      rcases Finset.mem_image.mp hxS with ⟨m, hm, rfl⟩
      rw [Finset.mem_range] at hm
      have hxIcc : uVal u m ∈ Set.Icc (0 : ℝ) 1 := by
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · rw [uVal_zero]; exact ⟨le_rfl, zero_le_one⟩
        · rw [uVal_of_pos u hm_pos]; exact Set.Ioo_subset_Icc_self (hu_n m hm_pos (by omega))
      have hr_mem_Sn : uOrderStat u n r.castSucc ∈ Sn := by
        rw [← orderEmbOfFin_image_uVal_eq_uOrderStat hu_n hinj_n hSn_card r]
        exact Finset.orderEmbOfFin_mem Sn hSn_card r
      rcases Finset.mem_image.mp hr_mem_Sn with ⟨m0, hm0, hm0_eq⟩; rw [Finset.mem_range] at hm0
      have hidx_eq : recFirstIdx u (uVal u m) (u (n + 1)) =
          recFirstIdx u (uVal u m) (uOrderStat u n r.castSucc) :=
        recFirstIdx_eq_of_lt' (by
          rw [hfirst_r_r1, ← hm0_eq]
          exact (recFirstIdx_uVal_le hu_n (by omega) (by omega) (hm0_eq ▸ hxne)).trans_lt
            (Nat.cast_lt.mpr (max_lt hm hm0)))
      have hord_x : (uVal u m < u (n + 1) ↔ uVal u m < uOrderStat u n r.castSucc) ∧
          (u (n + 1) < uVal u m ↔ uOrderStat u n r.castSucc < uVal u m) := by
        have hmem : uVal u m ∈ Set.range (Sn.orderEmbOfFin hSn_card) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩
        obtain ⟨idx, hidx⟩ := hmem
        have hidx_stat : uOrderStat u n idx.castSucc = uVal u m := by
          rw [← orderEmbOfFin_image_uVal_eq_uOrderStat hu_n hinj_n hSn_card idx]; exact hidx
        have hsm := strictMono_uOrderStat_fin hu_n hinj_n
        rcases lt_or_gt_of_ne (fun heq : idx = r ↦ hxne (by rw [← hidx_stat, heq])) with h1 | h2
        · have hlt1 := hidx_stat ▸ hsm (Fin.castSucc_lt_castSucc_iff.mpr h1)
          exact ⟨iff_of_true (hlt1.trans hlo) hlt1, iff_of_false (hlt1.trans hlo).asymm hlt1.asymm⟩
        · have hgt1 := hidx_stat ▸ hsm (Fin.castSucc_lt_castSucc_iff.mpr h2)
          have hgt2 := hhi.trans_le (hidx_stat ▸ hsm.monotone (Fin.succ_le_castSucc_iff.mpr h2))
          exact ⟨iff_of_false hgt2.asymm hgt1.asymm, iff_of_true hgt2 hgt1⟩
      have h1_Icc : uOrderStat u n r.castSucc ∈ Set.Icc (0 : ℝ) 1 := by
        rw [uOrderStat_def]; exact uWithEnds_mem_Icc_fin hu_n _
      have h2_Icc : u (n + 1) ∈ Set.Icc (0 : ℝ) 1 :=
        Set.Ioo_subset_Icc_self (hu (n + 1) (by omega) le_rfl)
      exact ⟨by simp only [recRel_def, hidx_eq, hord_x.1, hord_x.2, hxIcc, h1_Icc, h2_Icc,
          true_and],
        by simp only [recRel_def, recFirstIdx_comm u _ (uVal u m), hidx_eq, hord_x.1, hord_x.2,
          hxIcc, h1_Icc, h2_Icc, true_and]⟩
    refine perm_eq_of_orderIso hszd fun a b ↦ ?_
    rw [PatternPerm.perm_deletePos_lt_iff, h_lt1, h_ltn]
    have hemp (x : Fin ((recLambda u s (n + 2)).deletePos h1lam ⟨k.val, hk_lt1⟩).size)
        (hlen : (if x.val < k.val then x.val else x.val + 1) < (recLambda u s (n + 2)).size) :
        Sn1.orderEmbOfFin hSn1_card
          ((⟨if x.val < k.val then x.val else x.val + 1, hlen⟩ :
            Fin (recLambda u s (n + 2)).size).cast hsz_n1) =
          if x.val = r.val then u (n + 1)
          else uOrderStat u n ((x.cast hszd).cast hsz_n).castSucc := by
      have hx : x.val < n + 1 := Nat.lt_of_lt_of_eq x.isLt (hszd.trans hsz_n)
      rw [Fin.cast_mk, orderEmbOfFin_succ_image_uVal hu hinj hSn1_card]
      dsimp only [k, r] at *
      simp only [Fin.val_cast] at *
      rcases lt_trichotomy x.val (recRank u n).val with hlt | heq | hgt
      · simp [hlt, hlt.le, hlt.ne]; congr 1
      · simp [heq]
      · have h1 : ¬ x.val < (recRank u n).val := not_lt.mpr hgt.le
        have h2 : ¬ x.val + 1 ≤ (recRank u n).val := by omega
        have h4 : x.val ≠ (recRank u n).val := hgt.ne'
        simp [h1, h2, h4]; congr 1
    rw [hemp a _, hemp b _]
    have hstat_mem (x : Fin ((recLambda u s (n + 2)).deletePos h1lam ⟨k.val, hk_lt1⟩).size) :
        uOrderStat u n ((x.cast hszd).cast hsz_n).castSucc ∈ Sn := by
      rw [← orderEmbOfFin_image_uVal_eq_uOrderStat hu_n hinj_n hSn_card]
      exact Finset.orderEmbOfFin_mem Sn hSn_card _
    have hstat_ne (x : Fin ((recLambda u s (n + 2)).deletePos h1lam ⟨k.val, hk_lt1⟩).size)
        (hx : x.val ≠ r.val) :
        uOrderStat u n ((x.cast hszd).cast hsz_n).castSucc ≠ uOrderStat u n r.castSucc :=
      fun heq ↦ hx (congrArg Fin.val (Fin.castSucc_injective _
        ((strictMono_uOrderStat_fin hu_n hinj_n).injective heq)))
    by_cases ha : a.val = r.val <;> by_cases hb : b.val = r.val
    · rw [ite_eq_left ha, ite_eq_left hb, show (a.cast hszd).cast hsz_n = (b.cast hszd).cast hsz_n
        from Fin.ext (ha.trans hb.symm)]; simp [recRel_irrefl]
    · rw [ite_eq_left ha, ite_eq_right hb, show (a.cast hszd).cast hsz_n = r from Fin.ext ha]
      exact (hrel_swap _ (hstat_mem b) (hstat_ne b hb)).2
    · rw [ite_eq_right ha, ite_eq_left hb, show (b.cast hszd).cast hsz_n = r from Fin.ext hb]
      exact (hrel_swap _ (hstat_mem a) (hstat_ne a ha)).1
    · rw [ite_eq_right ha, ite_eq_right hb]
  refine ⟨h_del_r, h_del_r1, ?_⟩
  have hr_Icc : uOrderStat u n r.castSucc ∈ Set.Icc (0 : ℝ) 1 := by
    rw [uOrderStat_def]; exact uWithEnds_mem_Icc_fin hu_n _
  have hr1_Icc : u (n + 1) ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Ioo_subset_Icc_self (hu (n + 1) (by omega) le_rfl)
  let p0 : Fin (recLambda u s (n + 2)).size := ⟨k.val, hk_lt1⟩
  let p1 : Fin (recLambda u s (n + 2)).size := ⟨k.val + 1, hk1_lt1⟩
  have hp0 : Sn1.orderEmbOfFin hSn1_card (p0.cast hsz_n1) = uOrderStat u n r.castSucc := by
    rw [Fin.cast_mk, orderEmbOfFin_succ_image_uVal hu hinj hSn1_card]
    dsimp [k, r]; rw [ite_eq_left le_rfl]; rfl
  have hp1 : Sn1.orderEmbOfFin hSn1_card (p1.cast hsz_n1) = u (n + 1) := by
    rw [Fin.cast_mk, orderEmbOfFin_succ_image_uVal hu hinj hSn1_card]
    dsimp [k, r]; rw [ite_eq_right (by omega), ite_eq_left rfl]
  by_cases hs : s (n + 1) = true
  · rw [ite_eq_left hs, h_lt1 p0 p1, hp0, hp1]
    exact (recRel_def u s _ _).mpr ⟨hr_Icc, hr1_Icc, n + 1, hfirst_r_r1, Or.inl ⟨hlo, hs⟩⟩
  · rw [ite_eq_right hs, h_lt1 p1 p0, hp0, hp1]
    exact (recRel_def u s _ _).mpr ⟨hr1_Icc, hr_Icc, n + 1,
      by rw [recFirstIdx_comm]; exact hfirst_r_r1, Or.inr ⟨hlo, Bool.eq_false_iff.mpr hs⟩⟩

/-- **Proposition 3.8** (`goodEvent` version): on `goodEvent`, `recLambda u s (n + 2)` equals
`(recLambda u s (n + 1)).inflate (s (n + 1)) ((recRank u n).cast _)`. -/
theorem recLambda_succ_eq_inflate_of_goodEvent {u : ℕ → ℝ} (hu : u ∈ goodEvent) (s : ℕ → Bool)
    (n : ℕ) :
    recLambda u s (n + 2) =
      (recLambda u s (n + 1)).inflate (s (n + 1))
        ((recRank u n).cast (size_recLambda_of_goodEvent hu s n).symm) :=
  recLambda_succ_eq_inflate s (fun j hj _ ↦ goodEvent_mem_Ioo hu hj)
    (fun a b h ↦ Fin.ext (by have := goodEvent_injective hu h; omega))

/-! ### 3. Proposition 3.9: Markov Representation of `(λ_n)_{n ≥ 1}` -/

/-- The coordinate map from `(U, S) ∈ ΩSeq` to the Markov innovation sequence
`(R_n - 1, S_{n+1}) ∈ ΩMarkov`. -/
def toMarkov (ω : ΩSeq) (n : ℕ) : Fin (n + 1) × Bool :=
  (recRank ω.1 n, ω.2 (n + 1))

theorem toMarkov_def (ω : ΩSeq) (n : ℕ) :
    toMarkov ω n = (recRank ω.1 n, ω.2 (n + 1)) := by
  rfl

@[simp]
theorem toMarkov_apply (ω : ΩSeq) (n : ℕ) :
    toMarkov ω n = (recRank ω.1 n, ω.2 (n + 1)) := by
  rfl

/-- For every `n : ℕ`, `u ↦ recRank u n` is Borel measurable. -/
theorem measurable_recRank (n : ℕ) : Measurable (fun u : ℕ → ℝ ↦ recRank u n) := by
  have hval : Measurable (fun u : ℕ → ℝ ↦ (recRank u n).val) := by
    have heq : (fun u : ℕ → ℝ ↦ (recRank u n).val) =
        fun u ↦ ∑ j ∈ Finset.Icc 1 n, if u j < u (n + 1) then 1 else 0 := by
      ext u; rw [recRank_eq_card_lt, Finset.card_filter]
    rw [heq]
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    exact Measurable.ite
      (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply (n + 1)))
      measurable_const measurable_const
  refine measurable_to_countable fun u ↦ ?_
  have hpre : (fun v : ℕ → ℝ ↦ recRank v n) ⁻¹' {recRank u n} =
      (fun v : ℕ → ℝ ↦ (recRank v n).val) ⁻¹' {(recRank u n).val} := by
    ext v; simp [Fin.ext_iff]
  rw [hpre]
  exact hval (measurableSet_singleton _)

/-- `toMarkov : ΩSeq → ΩMarkov` is Borel measurable. -/
theorem measurable_toMarkov : Measurable toMarkov :=
  measurable_pi_iff.mpr fun n ↦
    ((measurable_recRank n).comp measurable_fst).prodMk
      ((measurable_pi_apply (n + 1)).comp measurable_snd)

/-- Pathwise coupling: whenever `(u j)_{j ≥ 1}` lie in `(0, 1)` and are pairwise distinct,
`recLambda u s (n + 1) = recSepPermPath (toMarkov (u, s)) n` for all `n : ℕ`. -/
theorem recLambda_succ_eq_recSepPermPath_toMarkov {u : ℕ → ℝ} {s : ℕ → Bool}
    (hu : ∀ j : ℕ, 1 ≤ j → u j ∈ Set.Ioo (0 : ℝ) 1)
    (hinj : Function.Injective (fun j : ℕ ↦ u (j + 1))) (n : ℕ) :
    recLambda u s (n + 1) = recSepPermPath (toMarkov (u, s)) n := by
  induction n with
  | zero => rw [recLambda_one, recSepPermPath_zero]
  | succ n ih =>
    have hu' : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → u j ∈ Set.Ioo (0 : ℝ) 1 := fun j hj _ ↦ hu j hj
    have hinj' : Function.Injective (fun j : Fin (n + 1) ↦ u (j.val + 1)) := fun a b h ↦
      Fin.ext (hinj h)
    rw [recLambda_succ_eq_inflate s hu' hinj', recSepPermPath_succ, toMarkov_apply]
    exact PatternPerm.inflate_congr ih (s (n + 1)) rfl

/-- Pathwise coupling on `goodEvent`. -/
theorem recLambda_succ_eq_recSepPermPath_toMarkov_of_goodEvent {u : ℕ → ℝ}
    (hu : u ∈ goodEvent) (s : ℕ → Bool) (n : ℕ) :
    recLambda u s (n + 1) = recSepPermPath (toMarkov (u, s)) n :=
  recLambda_succ_eq_recSepPermPath_toMarkov
    (fun _ hj ↦ goodEvent_mem_Ioo hu hj) (goodEvent_injective hu) n

/-- Almost-sure pathwise coupling under `recProbMeasure p`. -/
theorem ae_recLambda_succ_eq_recSepPermPath_toMarkov (p : unitInterval) :
    ∀ᵐ ω ∂(recProbMeasure p), ∀ n : ℕ,
      recLambda ω.1 ω.2 (n + 1) = recSepPermPath (toMarkov ω) n :=
  (ae_goodEvent p).mono fun ω hω n ↦
    recLambda_succ_eq_recSepPermPath_toMarkov_of_goodEvent hω ω.2 n

private def rankOfPerm (N : ℕ) (τ : Equiv.Perm (Fin N)) (k : Fin N) : Fin (k.val + 1) :=
  ⟨(Finset.univ.filter fun j : Fin N ↦ j.val < k.val ∧ τ j < τ k).card, by
    have hsub : Finset.univ.filter (fun j : Fin N ↦ j.val < k.val ∧ τ j < τ k) ⊆
        Finset.Iio k := fun j hj ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2.1
    simpa [Fin.card_Iio] using Nat.lt_succ_of_le (Finset.card_le_card hsub)⟩

private lemma rankOfPerm_injective : ∀ N : ℕ, Function.Injective (rankOfPerm N)
  | 0 => fun τ₁ τ₂ _ ↦ Subsingleton.elim τ₁ τ₂
  | N + 1 => fun τ₁ τ₂ h ↦ by
    have hlast_eq : ∀ τ : Equiv.Perm (Fin (N + 1)),
        (rankOfPerm (N + 1) τ (Fin.last N)).val = (τ (Fin.last N)).val := fun τ ↦ by
      dsimp only [rankOfPerm]
      rw [← Fin.card_Iio (τ (Fin.last N))]
      refine Finset.card_bij (fun j _ ↦ τ j)
        (fun j hj ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2.2)
        (fun _ _ _ _ heq ↦ τ.injective heq) (fun y hy ↦ ?_)
      obtain ⟨j, rfl⟩ := τ.surjective y
      have hlt : τ j < τ (Fin.last N) := Finset.mem_Iio.mp hy
      have hj_lt : j.val < (Fin.last N).val := by
        have hne : j ≠ Fin.last N := fun he ↦ by subst he; exact lt_irrefl _ hlt
        rw [Fin.val_last]; exact Fin.val_lt_last hne
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt, hlt⟩, rfl⟩
    have hv : τ₁ (Fin.last N) = τ₂ (Fin.last N) := Fin.ext (by
      rw [← hlast_eq τ₁, ← hlast_eq τ₂]
      exact congrArg Fin.val (congrFun h (Fin.last N)))
    set v := τ₁ (Fin.last N)
    have hdrop : ∀ τ : Equiv.Perm (Fin (N + 1)), τ (Fin.last N) = v →
        ∃ τ' : Equiv.Perm (Fin N), ∀ j : Fin N, v.succAbove (τ' j) = τ j.castSucc :=
      fun τ hτ ↦ by
        have hne : ∀ j : Fin N, τ j.castSucc ≠ v :=
          fun j ↦ hτ ▸ τ.injective.ne (Fin.castSucc_lt_last j).ne
        let f : Fin N → Fin N := fun j ↦ (Fin.exists_succAbove_eq (hne j)).choose
        have hf_spec : ∀ j : Fin N, v.succAbove (f j) = τ j.castSucc :=
          fun j ↦ (Fin.exists_succAbove_eq (hne j)).choose_spec
        have hf_inj : Function.Injective f := fun a b hab ↦
          Fin.castSucc_injective N (τ.injective
            ((hf_spec a).symm.trans ((congrArg v.succAbove hab).trans (hf_spec b))))
        exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
          ⟨hf_inj, rfl⟩), fun j ↦ hf_spec j⟩
    obtain ⟨τ₁', hτ₁'⟩ := hdrop τ₁ rfl
    obtain ⟨τ₂', hτ₂'⟩ := hdrop τ₂ hv.symm
    have hrank' : rankOfPerm N τ₁' = rankOfPerm N τ₂' := by
      ext k
      have hk := congrArg Fin.val (congrFun h k.castSucc)
      have hsum : ∀ (τ : Equiv.Perm (Fin (N + 1))) (τ' : Equiv.Perm (Fin N)),
          (∀ j : Fin N, v.succAbove (τ' j) = τ j.castSucc) →
          (Finset.univ.filter fun j : Fin (N + 1) ↦
            j.val < k.castSucc.val ∧ τ j < τ k.castSucc).card =
          (Finset.univ.filter fun j : Fin N ↦ j.val < k.val ∧ τ' j < τ' k).card :=
        fun τ τ' hτ' ↦ by
          refine Finset.card_bij
            (fun j hj ↦ (⟨j.val, by
              have hjk := (Finset.mem_filter.mp hj).2.1
              rw [Fin.val_castSucc] at hjk; exact hjk.trans k.isLt⟩ : Fin N))
            (fun j hj ↦ ?_)
            (fun _ _ _ _ heq ↦ Fin.ext (congrArg (@Fin.val N) heq))
            (fun j hj ↦ ?_)
          · obtain ⟨_, hjk, hτjk⟩ := Finset.mem_filter.mp hj
            rw [Fin.val_castSucc] at hjk
            have hj_eq : (⟨j.val, hjk.trans k.isLt⟩ : Fin N).castSucc = j := Fin.ext rfl
            have hlt : v.succAbove (τ' ⟨j.val, hjk.trans k.isLt⟩) < v.succAbove (τ' k) := by
              rw [hτ', hτ', hj_eq]; exact hτjk
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk,
              (Fin.succAbove_lt_succAbove_iff (p := v)).mp hlt⟩
          · obtain ⟨_, hjk, hτjk⟩ := Finset.mem_filter.mp hj
            refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, ?_⟩, Fin.ext rfl⟩
            rw [← hτ', ← hτ']; exact Fin.succAbove_lt_succAbove_iff.mpr hτjk
      dsimp only [rankOfPerm] at hk ⊢
      rw [← hsum τ₁ τ₁' hτ₁', ← hsum τ₂ τ₂' hτ₂']; exact hk
    have hτ_eq : τ₁' = τ₂' := rankOfPerm_injective N hrank'
    refine Equiv.ext fun x ↦ ?_
    rcases Fin.eq_castSucc_or_eq_last x with ⟨j, rfl⟩ | rfl
    · rw [← hτ₁', ← hτ₂', hτ_eq]
    · exact hv

private lemma rankOfPerm_bijective (N : ℕ) : Function.Bijective (rankOfPerm N) := by
  refine (Fintype.bijective_iff_injective_and_card (rankOfPerm N)).mpr
    ⟨rankOfPerm_injective N, ?_⟩
  rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ i + 1) N,
    Finset.prod_range_add_one_eq_factorial]

private def rankFin (N : ℕ) (x : Fin N → ℝ) (k : Fin N) : Fin (k.val + 1) :=
  ⟨(Finset.univ.filter fun j : Fin N ↦ j.val < k.val ∧ x j < x k).card, by
    have hsub : Finset.univ.filter (fun j : Fin N ↦ j.val < k.val ∧ x j < x k) ⊆
        Finset.Iio k := fun j hj ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2.1
    simpa [Fin.card_Iio] using Nat.lt_succ_of_le (Finset.card_le_card hsub)⟩

private lemma measurable_rankFin (N : ℕ) : Measurable (rankFin N) := by
  refine measurable_to_countable fun x ↦ ?_
  have hpre : rankFin N ⁻¹' {rankFin N x} =
      ⋂ k : Fin N, {y : Fin N → ℝ | (rankFin N y k).val = (rankFin N x k).val} := by
    ext y; simp [funext_iff, Fin.ext_iff]
  rw [hpre]
  refine MeasurableSet.iInter fun k ↦ ?_
  have hmeas_k : Measurable (fun y : Fin N → ℝ ↦ (rankFin N y k).val) := by
    have heq : (fun y : Fin N → ℝ ↦ (rankFin N y k).val) =
        fun y ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
          if y j < y k then 1 else 0 := by
      ext y; simp only [rankFin]; rw [← Finset.filter_filter, Finset.card_filter]
    rw [heq]
    exact Finset.measurable_sum _ fun j _ ↦ Measurable.ite
      (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply k))
      measurable_const measurable_const
  exact hmeas_k (measurableSet_singleton _)

private lemma map_rankFin_pi (N : ℕ) :
    (Measure.pi fun _ : Fin N ↦ unitUniformMeasure).map (rankFin N) =
      Measure.pi fun k : Fin N ↦ uniformOn (Set.univ : Set (Fin (k.val + 1))) := by
  let μN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ unitUniformMeasure
  let orderSet (τ : Equiv.Perm (Fin N)) : Set (Fin N → ℝ) :=
    {x | ∀ a b : Fin N, τ a < τ b → x a < x b}
  have horder_meas : ∀ τ : Equiv.Perm (Fin N), MeasurableSet (orderSet τ) := fun τ ↦ by
    have heq : orderSet τ =
        ⋂ a : Fin N, ⋂ b ∈ Finset.univ.filter (fun b : Fin N ↦ τ a < τ b),
          {x : Fin N → ℝ | x a < x b} := by
      ext x; simp [orderSet]
    rw [heq]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)
  have horder_rank : ∀ τ x, x ∈ orderSet τ → rankFin N x = rankOfPerm N τ := fun τ x hx ↦ by
    ext k; simp only [rankFin, rankOfPerm]
    refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ and_congr_right fun _ ↦
      ⟨fun hlt ↦ ?_, fun hlt ↦ hx j k hlt⟩)
    rcases lt_trichotomy (τ j) (τ k) with h | h | h
    · exact h
    · rw [τ.injective h] at hlt; exact absurd hlt (lt_irrefl _)
    · exact absurd ((hx k j h).trans hlt) (lt_irrefl _)
  have hdisj : Pairwise (Disjoint on orderSet) := fun τ₁ τ₂ hne ↦
    Set.disjoint_left.mpr fun x h1 h2 ↦ hne (rankOfPerm_injective N
      ((horder_rank τ₁ x h1).symm.trans (horder_rank τ₂ x h2)))
  have heq_meas : ∀ τ : Equiv.Perm (Fin N), μN (orderSet τ) = μN (orderSet 1) := fun τ ↦ by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) τ
    have hmp : MeasurePreserving e μN μN :=
      measurePreserving_piCongrLeft (fun _ : Fin N ↦ unitUniformMeasure) τ
    have he : ∀ (x : Fin N → ℝ) (i : Fin N), e x (τ i) = x i := fun x i ↦
      Equiv.piCongrLeft_apply_apply (fun _ : Fin N ↦ ℝ) τ x i
    have hpre : e ⁻¹' orderSet 1 = orderSet τ := by
      ext x; simp only [Set.mem_preimage, orderSet, Set.mem_ofPred_eq]
      refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
      · rw [← he x a, ← he x b]; exact h (τ a) (τ b) hab
      · rw [← Equiv.apply_symm_apply τ a, ← Equiv.apply_symm_apply τ b, he x _, he x _]
        exact h _ _ (by simpa using hab)
    rw [← hpre, hmp.measure_preimage (horder_meas 1).nullMeasurableSet]
  have injSet_ae : ∀ᵐ x ∂μN, Function.Injective x := by
    have hall : ∀ i j : Fin N, i ≠ j → μN {x | x i = x j} = 0 := fun i j hij ↦ by
      have hae : ∀ᵐ x ∂μN, x i ≠ x j := by
        dsimp only [μN]; rw [← Measure.infinitePi_eq_pi]
        exact TauCeti.Probability.ae_eval_ne_eval_infinitePi
          (fun _ : Fin N ↦ unitUniformMeasure) hij
      simpa [ae_iff] using hae
    rw [ae_iff]
    have hsub : {x : Fin N → ℝ | ¬ Function.Injective x} ⊆
        ⋃ i : Fin N, ⋃ j ∈ Finset.univ.filter (fun j : Fin N ↦ i ≠ j),
          {x : Fin N → ℝ | x i = x j} := fun x hx ↦ by
      dsimp only [Set.mem_ofPred_eq, Function.Injective] at hx; push Not at hx
      rcases hx with ⟨i, j, heq, hne⟩
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, heq⟩⟩⟩
    exact measure_mono_null hsub (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
      measure_iUnion_null fun hij ↦ hall i j (Finset.mem_filter.mp hij).2)
  have hmem_order : ∀ x : Fin N → ℝ, Function.Injective x →
      x ∈ orderSet (Tuple.sort x).symm := fun x hx a b hab ↦ by
    have hm : (x ∘ Tuple.sort x) ((Tuple.sort x).symm a) ≤
        (x ∘ Tuple.sort x) ((Tuple.sort x).symm b) := Tuple.monotone_sort x hab.le
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hm
    exact lt_of_le_of_ne hm fun heq ↦ hab.ne (congrArg (Tuple.sort x).symm (hx heq))
  have hunion_ae : μN (⋃ τ : Equiv.Perm (Fin N), orderSet τ) = 1 := by
    have hsub_compl : (⋃ τ : Equiv.Perm (Fin N), orderSet τ)ᶜ ⊆
        {x : Fin N → ℝ | ¬ Function.Injective x} :=
      fun x hx h ↦ hx (Set.mem_iUnion.mpr ⟨(Tuple.sort x).symm, hmem_order x h⟩)
    have h0 : μN (⋃ τ : Equiv.Perm (Fin N), orderSet τ)ᶜ = 0 :=
      measure_mono_null hsub_compl (ae_iff.mp injSet_ae)
    exact (prob_compl_eq_zero_iff (MeasurableSet.iUnion horder_meas)).mp h0
  have hsum : (N.factorial : ℝ≥0∞) * μN (orderSet 1) = 1 := by
    calc (N.factorial : ℝ≥0∞) * μN (orderSet 1)
        = ∑ _τ : Equiv.Perm (Fin N), μN (orderSet 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
      _ = ∑ τ : Equiv.Perm (Fin N), μN (orderSet τ) :=
          Finset.sum_congr rfl fun τ _ ↦ (heq_meas τ).symm
      _ = μN (⋃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), orderSet τ) := by
          rw [measure_biUnion_finset (fun a _ b _ hab ↦ hdisj hab) (fun a _ ↦ horder_meas a)]
      _ = μN (⋃ τ : Equiv.Perm (Fin N), orderSet τ) := by simp
      _ = 1 := hunion_ae
  have horder_val : ∀ τ : Equiv.Perm (Fin N), μN (orderSet τ) = (N.factorial : ℝ≥0∞)⁻¹ :=
    fun τ ↦ by rw [mul_comm, ← heq_meas τ] at hsum; exact ENNReal.eq_inv_of_mul_eq_one_left hsum
  refine Measure.ext_of_singleton fun r ↦ ?_
  obtain ⟨τ, rfl⟩ := (rankOfPerm_bijective N).surjective r
  rw [Measure.map_apply (measurable_rankFin N) (measurableSet_singleton _), Measure.pi_singleton]
  have hpre_eq : μN (rankFin N ⁻¹' {rankOfPerm N τ}) = μN (orderSet τ) := by
    refine measure_congr ?_
    filter_upwards [injSet_ae] with x hx
    change rankFin N x = rankOfPerm N τ ↔ x ∈ orderSet τ
    refine ⟨fun hr ↦ ?_, fun hxτ ↦ horder_rank τ x hxτ⟩
    have hτ' : (Tuple.sort x).symm = τ :=
      rankOfPerm_injective N ((horder_rank _ x (hmem_order x hx)).symm.trans hr)
    exact hτ' ▸ hmem_order x hx
  rw [hpre_eq, horder_val τ]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
  have h1 : (∏ k : Fin N, (1 : ℝ≥0∞) / ((k.val + 1 : ℕ) : ℝ≥0∞)) =
      (∏ k : Fin N, ((k.val + 1 : ℕ) : ℝ≥0∞)⁻¹) :=
    Finset.prod_congr rfl fun k _ ↦ one_div _
  rw [show (∏ k : Fin N, (1 : ℝ≥0∞) / ↑(k.val + 1)) =
      ∏ k : Fin N, (1 : ℝ≥0∞) / ((k.val + 1 : ℕ) : ℝ≥0∞) from rfl, h1,
    ← ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _),
    Fin.prod_univ_eq_prod_range (fun i ↦ ((i + 1 : ℕ) : ℝ≥0∞)), ← Nat.cast_prod,
    Finset.prod_range_add_one_eq_factorial]

/-- The rank sequence `(recRank u n)_{n ≥ 0}` has independent `Uniform(Fin (n + 1))`
coordinates under `Measure.infinitePi fun _ ↦ unitUniformMeasure`. -/
theorem map_recRank_infinitePi :
    (Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure).map (fun u n ↦ recRank u n) =
      Measure.infinitePi fun n : ℕ ↦ uniformOn (Set.univ : Set (Fin (n + 1))) := by
  let μU := Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure
  let ν := Measure.infinitePi fun n : ℕ ↦ uniformOn (Set.univ : Set (Fin (n + 1)))
  have hmeas_rec : Measurable (fun u : ℕ → ℝ ↦ fun n : ℕ ↦ recRank u n) :=
    measurable_pi_iff.mpr measurable_recRank
  refine Measure.eq_infinitePi _ fun s t mt ↦ ?_
  let N : ℕ := s.sup id + 1
  have hsN : ∀ i ∈ s, i < N := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let proj : (ℕ → ℝ) → Fin N → ℝ := fun u i ↦ u (i.val + 1)
  have hproj_inj : Function.Injective (fun i : Fin N ↦ i.val + 1) := fun a b h ↦
    Fin.ext (by dsimp at h; omega)
  have hmap_proj : μU.map proj = Measure.pi fun _ : Fin N ↦ unitUniformMeasure := by
    rw [Measure.map_infinitePi_infinitePi_of_inj hproj_inj, Measure.infinitePi_eq_pi]
  have hcomp : (fun u : ℕ → ℝ ↦ fun k : Fin N ↦ recRank u k.val) = rankFin N ∘ proj := by
    ext u k; simp only [Function.comp_apply, rankFin, recRank, proj]
    refine Finset.card_bij
      (fun j hj ↦ (⟨j - 1, by
        have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1; omega⟩ : Fin N))
      (fun j hj ↦ by
        have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩
        simpa [show j - 1 + 1 = j by omega] using (Finset.mem_filter.mp hj).2)
      (fun a ha b hb heq ↦ by
        have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        have hb1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
        have hv := congrArg Fin.val heq; dsimp at hv; omega)
      (fun m hm ↦ ?_)
    have hm' := (Finset.mem_filter.mp hm).2
    exact ⟨m.val + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.succ_pos _, Nat.succ_le_of_lt hm'.1⟩, hm'.2⟩, Fin.ext rfl⟩
  have hmap_N : (μU.map (fun u n ↦ recRank u n)).map (fun c (k : Fin N) ↦ c k.val) =
      Measure.pi fun k : Fin N ↦ uniformOn (Set.univ : Set (Fin (k.val + 1))) := by
    rw [Measure.map_map (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val) hmeas_rec]
    change μU.map (fun u (k : Fin N) ↦ recRank u k.val) = _
    rw [hcomp, ← Measure.map_map (measurable_rankFin N)
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k.val + 1)), hmap_proj, map_rankFin_pi]
  let A : Set (∀ k : Fin N, Fin (k.val + 1)) :=
    ⋂ i : s, {c | c ⟨i.val, hsN i.val i.2⟩ ∈ t i.val}
  have hA_meas : MeasurableSet A :=
    MeasurableSet.iInter fun i ↦ (mt i.val).preimage
      (measurable_pi_apply (⟨i.val, hsN i.val i.2⟩ : Fin N))
  have hpre_A : (fun c : ∀ n : ℕ, Fin (n + 1) ↦ fun k : Fin N ↦ c k.val) ⁻¹' A =
      (s : Set ℕ).pi t := by
    ext c; simp [A, Set.mem_pi]
  have hν_N : ν.map (fun c (k : Fin N) ↦ c k.val) =
      Measure.pi fun k : Fin N ↦ uniformOn (Set.univ : Set (Fin (k.val + 1))) := by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  calc (μU.map (fun u n ↦ recRank u n)) ((s : Set ℕ).pi t)
      = ((μU.map (fun u n ↦ recRank u n)).map (fun c (k : Fin N) ↦ c k.val)) A := by
          rw [Measure.map_apply (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val) hA_meas,
            hpre_A]
    _ = (ν.map (fun c (k : Fin N) ↦ c k.val)) A := by rw [hmap_N, hν_N]
    _ = ν ((s : Set ℕ).pi t) := by
          rw [Measure.map_apply (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val) hA_meas,
            hpre_A]
    _ = ∏ i ∈ s, uniformOn (Set.univ : Set (Fin (i + 1))) (t i) :=
          Measure.infinitePi_pi _ fun i _ ↦ mt i

/-- Under `recProbMeasure p`, `toMarkov` has law `recMarkovMeasure p`. -/
theorem map_toMarkov_recProbMeasure (p : unitInterval) :
    (recProbMeasure p).map toMarkov = recMarkovMeasure p := by
  let μU := Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure
  let μS := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false p
  let μR := Measure.infinitePi fun n : ℕ ↦ uniformOn (Set.univ : Set (Fin (n + 1)))
  have hf_meas : Measurable (fun u : ℕ → ℝ ↦ fun n : ℕ ↦ recRank u n) :=
    measurable_pi_iff.mpr measurable_recRank
  have hg_meas : Measurable (fun s : ℕ → Bool ↦ fun n : ℕ ↦ s (n + 1)) :=
    measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1)
  have hzip_meas : Measurable (fun q : (∀ n : ℕ, Fin (n + 1)) × (ℕ → Bool) ↦
      fun n ↦ (q.1 n, q.2 n)) :=
    measurable_pi_iff.mpr fun n ↦
      ((measurable_pi_apply n).comp measurable_fst).prodMk
        ((measurable_pi_apply n).comp measurable_snd)
  have hS_map : μS.map (fun s n ↦ s (n + 1)) = μS :=
    Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective
  have hprod : (recProbMeasure p).map toMarkov =
      (μR.prod μS).map (fun q n ↦ (q.1 n, q.2 n)) := by
    have hcomp : toMarkov = (fun q : (∀ n : ℕ, Fin (n + 1)) × (ℕ → Bool) ↦
        fun n ↦ (q.1 n, q.2 n)) ∘
        Prod.map (fun u n ↦ recRank u n) (fun s n ↦ s (n + 1)) := rfl
    rw [hcomp, ← Measure.map_map hzip_meas (hf_meas.prodMap hg_meas), recProbMeasure_def,
      ← Measure.map_prod_map μU μS hf_meas hg_meas, map_recRank_infinitePi, hS_map]
  rw [hprod, recMarkovMeasure_def]
  refine Measure.eq_infinitePi _ fun s t mt ↦ ?_
  have hzip_s : ((μR.prod μS).map (fun q (i : s) ↦ (q.1 i.val, q.2 i.val))) =
      Measure.pi fun i : s ↦ (uniformOn (Set.univ : Set (Fin (i.val + 1)))).prod
        (bernoulliMeasure true false p) := by
    refine Measure.ext_of_singleton fun f ↦ ?_
    have hmeas_s : Measurable (fun q : (∀ n : ℕ, Fin (n + 1)) × (ℕ → Bool) ↦
        fun i : s ↦ (q.1 i.val, q.2 i.val)) :=
      measurable_pi_iff.mpr fun i ↦
        ((measurable_pi_apply i.val).comp measurable_fst).prodMk
          ((measurable_pi_apply i.val).comp measurable_snd)
    rw [Measure.map_apply hmeas_s (measurableSet_singleton _), Measure.pi_singleton]
    have hres : ((μR.prod μS).map (Prod.map s.restrict s.restrict)) =
        (Measure.pi fun i : s ↦ uniformOn (Set.univ : Set (Fin (i.val + 1)))).prod
          (Measure.pi fun _ : s ↦ bernoulliMeasure true false p) := by
      rw [← Measure.map_prod_map μR μS (Finset.measurable_restrict s)
          (Finset.measurable_restrict s),
        Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
    let f1 : ∀ i : s, Fin (i.val + 1) := fun i ↦ (f i).1
    let f2 : ∀ _ : s, Bool := fun i ↦ (f i).2
    let resMap : (∀ n : ℕ, Fin (n + 1)) × (ℕ → Bool) →
        (∀ i : s, Fin (i.val + 1)) × (s → Bool) :=
      Prod.map s.restrict s.restrict
    have hpre_f : (fun q : (∀ n : ℕ, Fin (n + 1)) × (ℕ → Bool) ↦
        fun i : s ↦ (q.1 i.val, q.2 i.val)) ⁻¹' {f} =
        resMap ⁻¹' {(f1, f2)} := by
      ext ⟨a, b⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Prod.ext_iff, resMap,
        Prod.map_apply, Finset.restrict, Subtype.forall, f1, f2]
      exact ⟨fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩,
        fun ⟨h1, h2⟩ i hi ↦ ⟨h1 i hi, h2 i hi⟩⟩
    rw [hpre_f, ← Measure.map_apply
      ((Finset.measurable_restrict s).prodMap (Finset.measurable_restrict s))
      (measurableSet_singleton _), hres, ← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.pi_singleton, Measure.pi_singleton, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  let A : Set (∀ i : s, Fin (i.val + 1) × Bool) := Set.univ.pi fun i : s ↦ t i.val
  have hA_meas : MeasurableSet A := MeasurableSet.univ_pi fun i ↦ mt i.val
  have hpre_A : (fun c : ΩMarkov ↦ fun i : s ↦ c i.val) ⁻¹' A = (s : Set ℕ).pi t := by
    ext c; simp [A, Set.mem_pi]
  calc ((μR.prod μS).map (fun q n ↦ (q.1 n, q.2 n))) ((s : Set ℕ).pi t)
      = (((μR.prod μS).map (fun q n ↦ (q.1 n, q.2 n))).map
          (fun c (i : s) ↦ c i.val)) A := by
          rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val) hA_meas,
            hpre_A]
    _ = ((μR.prod μS).map (fun q (i : s) ↦ (q.1 i.val, q.2 i.val))) A := by
          rw [Measure.map_map (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val) hzip_meas]
          rfl
    _ = ∏ i ∈ s, ((uniformOn (Set.univ : Set (Fin (i + 1)))).prod
          (bernoulliMeasure true false p)) (t i) := by
          rw [hzip_s]; dsimp only [A]; rw [Measure.pi_pi]
          exact Finset.prod_coe_sort s fun i ↦
            ((uniformOn (Set.univ : Set (Fin (i + 1)))).prod
              (bernoulliMeasure true false p)) (t i)

/-- The Markovian path map `recSepPermPath : ΩMarkov → ℕ → PatternPerm` is measurable. -/
theorem measurable_recSepPermPath : Measurable recSepPermPath := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  induction n with
  | zero => simpa only [recSepPermPath_zero] using measurable_const
  | succ n ih =>
    have heq : (fun c : ΩMarkov ↦ recSepPermPath c (n + 1)) =
        (fun q : PatternPerm × (Fin (n + 1) × Bool) ↦
          if h : q.1.size = n + 1 then q.1.inflate q.2.2 (q.2.1.cast h.symm) else q.1) ∘
        fun c : ΩMarkov ↦ (recSepPermPath c n, c n) := by
      ext c; simp [recSepPermPath_succ, size_recSepPermPath]
    rw [heq]
    exact (Measurable.of_discrete).comp (ih.prodMk (measurable_pi_apply n))

/-- **Proposition 3.9** (process equality): `(λ_{n+1})_{n ≥ 0}` under `recProbMeasure p` has
the same joint distribution as `(σ^{(n+1),p})_{n ≥ 0}` under `recMarkovMeasure p`. -/
theorem map_recLambdaPath_recProbMeasure (p : unitInterval) :
    (recProbMeasure p).map (fun ω n ↦ recLambda ω.1 ω.2 (n + 1)) =
      (recMarkovMeasure p).map recSepPermPath := by
  have hrec_ae : (fun ω : ΩSeq ↦ fun n : ℕ ↦ recLambda ω.1 ω.2 (n + 1)) =ᵐ[recProbMeasure p]
      recSepPermPath ∘ toMarkov :=
    (ae_recLambda_succ_eq_recSepPermPath_toMarkov p).mono fun ω hω ↦ funext hω
  rw [Measure.map_congr hrec_ae, ← Measure.map_map measurable_recSepPermPath measurable_toMarkov,
    map_toMarkov_recProbMeasure]

/-- **Proposition 3.9** (one-dimensional marginal): for every `n : ℕ`, `recLambda ω.1 ω.2 n`
under `recProbMeasure p` has the same law as `recSepPerm c n` under `recMarkovMeasure p`. -/
theorem map_recLambda_recProbMeasure (p : unitInterval) (n : ℕ) :
    (recProbMeasure p).map (fun ω ↦ recLambda ω.1 ω.2 n) =
      (recMarkovMeasure p).map (fun c ↦ recSepPerm c n) := by
  cases n with
  | zero =>
    simp only [recLambda_zero, recSepPerm_zero, Measure.map_const, measure_univ, one_smul]
  | succ m =>
    have hrec_ae : (fun ω : ΩSeq ↦ recLambda ω.1 ω.2 (m + 1)) =ᵐ[recProbMeasure p]
        (fun f : ℕ → PatternPerm ↦ f m) ∘ (recSepPermPath ∘ toMarkov) :=
      (ae_recLambda_succ_eq_recSepPermPath_toMarkov p).mono fun ω hω ↦ hω m
    have h2 : (fun c : ΩMarkov ↦ recSepPerm c (m + 1)) =
        (fun f : ℕ → PatternPerm ↦ f m) ∘ recSepPermPath := by
      ext c; simp [recSepPerm_succ]
    calc (recProbMeasure p).map (fun ω ↦ recLambda ω.1 ω.2 (m + 1))
        = (recProbMeasure p).map ((fun f : ℕ → PatternPerm ↦ f m) ∘ (recSepPermPath ∘ toMarkov)) :=
          Measure.map_congr hrec_ae
      _ = ((recProbMeasure p).map (recSepPermPath ∘ toMarkov)).map (fun f ↦ f m) :=
          (Measure.map_map (measurable_pi_apply m)
            (measurable_recSepPermPath.comp measurable_toMarkov)).symm
      _ = ((recMarkovMeasure p).map recSepPermPath).map (fun f ↦ f m) := by
          rw [← Measure.map_map measurable_recSepPermPath measurable_toMarkov,
            map_toMarkov_recProbMeasure]
      _ = (recMarkovMeasure p).map (fun c ↦ recSepPerm c (m + 1)) := by
          rw [Measure.map_map (measurable_pi_apply m) measurable_recSepPermPath, ← h2]

end Papers.arxiv_2306_04278
