module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v1),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09013.DyadicBucketing

/-!
# Directed Graph Bias Bounds and Case 1 Analysis (Uneven Edges)

Formalization of Sections 4.3 and 4.4 (`main.tex:1010-1265`) of Xi Chen and Cassandra Marcussen,
*"Uniformity Testing over Hypergrids with Subcube Conditioning"* (`arXiv:2302.09013v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Conditioned-marginal and bias identities**: `coordMarginal_condPMF_seqRestriction`,
  `coordBias_condPMF_seqRestriction`, and the coordinate-subset `biasNormSq` lower bound
  `sum_sq_coordBias_le_biasNormSq_seqRestriction`.
- **Graph-to-bias lower bound**: `lemma3_7` relating the uneven and scale
  digraphs on `projPMF (seqSet (punctureSeq π i))ᶜ p` to the conditioned coordinate bias.
- **$t$-contributing predicate and double counting**: `IsTContributingUneven`, `claim3_9Helper`
  (`\label{Lemma3.9Helper}`, fixing
  the `[d+1]` index range typo to arbitrary distinct indices in `Fin (t + 1)`), and `lemma3_9`.
- **Punctured sequence expectation bridge and Case 1 bound**: `expectPMF_uniformSeqPMF_succ`,
  `expectPMF_seqRestrictionPMF_succ`, and `lemma3_1_case1` (`\label{Lemma3.1}`, Case 1).

## Main declarations

- `Papers.arxiv_2302_09013.coordMarginal_condPMF_seqRestriction`,
  `Papers.arxiv_2302_09013.coordBias_condPMF_seqRestriction`,
  `Papers.arxiv_2302_09013.sum_sq_coordBias_le_biasNormSq_seqRestriction`
- `Papers.arxiv_2302_09013.lemma3_7`
- `Papers.arxiv_2302_09013.IsTContributingUneven`,
  `Papers.arxiv_2302_09013.claim3_9Helper`, `Papers.arxiv_2302_09013.lemma3_9`
- `Papers.arxiv_2302_09013.expectPMF_uniformSeqPMF_succ`,
  `Papers.arxiv_2302_09013.expectPMF_seqRestrictionPMF_succ`,
  `Papers.arxiv_2302_09013.lemma3_1_case1`

## Source correspondence

- Section 4.3 (`\label{sec:haha1}`, `main.tex:1010-1094`):
  `coordMarginal_condPMF_seqRestriction`, `coordBias_condPMF_seqRestriction`, `lemma3_7`.
- Section 4.4 (`\label{sec:haha2}`, `main.tex:1096-1265`): `IsTContributingUneven`,
  `claim3_9Helper`, `lemma3_9`, `expectPMF_seqRestrictionPMF_succ`, `lemma3_1_case1`.

## Formalization Notes

In `Claim \ref{Lemma3.9Helper}` (`main.tex:1128`), the index range is written $i \ne j \in [d+1]$
rather than $i \ne j \in [t+1]$ (or among the $d+1$ selected indices in $[t+1]$); `claim3_9Helper`
is stated for arbitrary distinct `i j : Fin (t + 1)`. Only the uneven edge along `π i` is needed
in the proof.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. Sequence-puncturing membership and conditioned marginal/bias identities -/

section ConditionedMarginalAndBias

/-- The punctured coordinate `π i` lies in the complement `(seqSet (punctureSeq π i))ᶜ`. -/
lemma mem_compl_seqSet_punctureSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (π : CoordSeq (t + 1) ι) (i : Fin (t + 1)) :
    π i ∈ ((seqSet (punctureSeq π i))ᶜ : Finset ι) := by
  rw [Finset.mem_compl, seqSet_punctureSeq]
  exact Finset.notMem_erase (π i) (seqSet π)

/-- Every coordinate `π i` of an ordered sequence `π` belongs to `stars (seqRestriction π y)`. -/
lemma mem_stars_seqRestriction {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    {k : ℕ} (π : CoordSeq k ι) (y : Hypergrid m) (i : Fin k) :
    π i ∈ stars (seqRestriction π y) := by
  rw [stars_seqRestriction, mem_seqSet_iff]
  exact ⟨i, rfl⟩

/-- Whenever `i ≠ j`, the coordinate `π i` lies in
`stars (seqRestriction (punctureSeq π j) y)`. -/
lemma mem_stars_seqRestriction_punctureSeq {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    {t : ℕ} (π : CoordSeq (t + 1) ι) (y : Hypergrid m) {i j : Fin (t + 1)} (hij : i ≠ j) :
    π i ∈ stars (seqRestriction (punctureSeq π j) y) := by
  rw [stars_seqRestriction, seqSet_punctureSeq, Finset.mem_erase]
  exact ⟨π.injective.ne hij, (mem_seqSet_iff π (π i)).mpr ⟨i, rfl⟩⟩

/-- Inserting `π i` back into `seqSet (punctureSeq π i)` recovers `seqSet π`. -/
lemma seqSet_eq_insert_punctureSeq {ι : Type*} [DecidableEq ι]
    {t : ℕ} (π : CoordSeq (t + 1) ι) (i : Fin (t + 1)) :
    seqSet π = insert (π i) (seqSet (punctureSeq π i)) := by
  rw [seqSet_punctureSeq, Finset.insert_erase ((mem_seqSet_iff π (π i)).mpr ⟨i, rfl⟩)]

/-- The complement `(seqSet π)ᶜ` equals `(seqSet (punctureSeq π i))ᶜ \ {π i}`. -/
lemma compl_seqSet_eq_sdiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (π : CoordSeq (t + 1) ι) (i : Fin (t + 1)) :
    (seqSet π)ᶜ = (seqSet (punctureSeq π i))ᶜ \ {π i} := by
  rw [seqSet_eq_insert_punctureSeq π i, Finset.compl_insert, Finset.sdiff_singleton_eq_erase]

/-- `seqRestriction τ y` coincides with `restrictionOfCompl (seqSet τ) (fun j ↦ y j.1)`. -/
lemma seqRestriction_eq_restrictionOfCompl {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    {k : ℕ} (τ : CoordSeq k ι) (y : Hypergrid m) :
    seqRestriction τ y = restrictionOfCompl (seqSet τ) (fun j ↦ y j.1) := by
  rw [seqRestriction_def, restrictionOfCompl_proj]

private lemma sum_cond_filter_eq_projPMF {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (i : Fin (t + 1)) (a : ZMod (m (π i))) :
    let T := seqSet (punctureSeq π i)
    let z : Hypergrid (fun j : (Tᶜ : Finset ι) ↦ m j.1) := fun j ↦ y j.1
    let i_bar : ↥(Tᶜ : Finset ι) := ⟨π i, mem_compl_seqSet_punctureSeq π i⟩
    let hi_stars : π i ∈ stars (seqRestriction π y) := mem_stars_seqRestriction π y i
    ∑ v ∈ univ.filter (fun v : Hypergrid (fun k : stars (seqRestriction π y) ↦ m k.1) ↦
        v ⟨π i, hi_stars⟩ = a),
      p.toProbDist (extendRestriction (seqRestriction π y) v) =
      (projPMF Tᶜ p).toProbDist (coordUpdate z i_bar a) := by
  intro T z i_bar hi_stars
  rw [toProbDist_projPMF]
  refine Finset.sum_bij (fun v _ ↦ extendRestriction (seqRestriction π y) v) ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_filter] at hv ⊢
    refine ⟨mem_univ _, ?_⟩
    ext ⟨j, hj⟩
    by_cases hji : (⟨j, hj⟩ : ↥(Tᶜ : Finset ι)) = i_bar
    · have hj_eq : j = π i := congrArg Subtype.val hji
      subst hj_eq
      rw [coordUpdate_same]
      exact (extendRestriction_mem_stars _ v ⟨π i, hi_stars⟩).trans hv.2
    · rw [coordUpdate_of_ne z a hji]
      have hj_ne : j ≠ π i := fun h ↦ hji (Subtype.ext h)
      have hj_not_S : j ∉ seqSet π := fun hmem ↦ (Finset.mem_compl.mp hj)
        (by dsimp only [T]; rw [seqSet_punctureSeq]; exact Finset.mem_erase.mpr ⟨hj_ne, hmem⟩)
      have hsome : seqRestriction π y j = some (y j) := by
        rw [seqRestriction_def, mkRestriction_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj_not_S)]
      exact extendRestriction_eq_some (seqRestriction π y) v hsome
  · exact fun _ _ _ _ heq ↦ extendRestriction_injective (seqRestriction π y) heq
  · intro x hx
    rw [mem_filter] at hx
    have hx_match : MatchesRestriction (seqRestriction π y) x := by
      rw [matchesRestriction_iff]
      intro j b hjb
      rw [seqRestriction_def, mkRestriction_apply] at hjb
      by_cases hjS : j ∈ seqSet π
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjS h] at hjb; cases hjb
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjS, Option.some.injEq] at hjb
        have hj_ne : j ≠ π i := fun h ↦ hjS (h ▸ (mem_seqSet_iff π (π i)).mpr ⟨i, rfl⟩)
        have hj_compl : j ∈ (Tᶜ : Finset ι) := by
          rw [Finset.mem_compl]; dsimp only [T]; rw [seqSet_punctureSeq]
          exact fun hm ↦ hjS (Finset.mem_erase.mp hm).2
        have hj_ne_bar : (⟨j, hj_compl⟩ : ↥(Tᶜ : Finset ι)) ≠ i_bar :=
          fun h ↦ hj_ne (congrArg Subtype.val h)
        have hxf := congrFun hx.2 ⟨j, hj_compl⟩
        rw [coordUpdate_of_ne z a hj_ne_bar] at hxf
        exact hxf.trans hjb
    refine ⟨fun k ↦ x k.1, mem_filter.mpr ⟨mem_univ _, ?_⟩, extendRestriction_proj hx_match⟩
    have hxf := congrFun hx.2 i_bar
    rwa [coordUpdate_same] at hxf
  · intro _ _; rfl

/-- If `subgridMass p (seqRestriction π y) = 0`, then `projPMF Tᶜ p` vanishes at every
single-coordinate update `coordUpdate z i_bar a`. -/
lemma toProbDist_projPMF_punctureSeq_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (i : Fin (t + 1)) (h0 : subgridMass p (seqRestriction π y) = 0)
    (a : ZMod (m (π i))) :
    let T := seqSet (punctureSeq π i)
    let z : Hypergrid (fun j : (Tᶜ : Finset ι) ↦ m j.1) := fun j ↦ y j.1
    let i_bar : ↥(Tᶜ : Finset ι) := ⟨π i, mem_compl_seqSet_punctureSeq π i⟩
    (projPMF Tᶜ p).toProbDist (coordUpdate z i_bar a) = 0 := by
  intro T z i_bar
  rw [← sum_cond_filter_eq_projPMF p π y i a]
  rw [subgridMass_def] at h0
  have hall0 : ∀ v : Hypergrid (fun k : stars (seqRestriction π y) ↦ m k.1),
      p.toProbDist (extendRestriction (seqRestriction π y) v) = 0 :=
    fun v ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ p.toProbDist_nonneg _)).mp h0 v
      (mem_univ v)
  exact Finset.sum_eq_zero fun v _ ↦ hall0 v

/-- Conditioned coordinate marginal along `π i` in `condPMF p (seqRestriction π y)` expressed via
the projected marginal `projPMF (seqSet (punctureSeq π i))ᶜ p`. -/
theorem coordMarginal_condPMF_seqRestriction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (i : Fin (t + 1)) (hpos : 0 < subgridMass p (seqRestriction π y))
    (a : ZMod (m (π i))) :
    let T := seqSet (punctureSeq π i)
    let ℓ := projPMF Tᶜ p
    let z : Hypergrid (fun j : (Tᶜ : Finset ι) ↦ m j.1) := fun j ↦ y j.1
    let i_bar : ↥(Tᶜ : Finset ι) := ⟨π i, mem_compl_seqSet_punctureSeq π i⟩
    let hi_stars : π i ∈ stars (seqRestriction π y) := mem_stars_seqRestriction π y i
    coordMarginal (condPMF p (seqRestriction π y)) ⟨π i, hi_stars⟩ a =
      ℓ.toProbDist (coordUpdate z i_bar a) / subgridMass p (seqRestriction π y) := by
  intro T ℓ z i_bar hi_stars
  rw [coordMarginal_eq_sum_filter]
  simp_rw [toProbDist_condPMF_of_pos p hpos]
  rw [← Finset.sum_div, sum_cond_filter_eq_projPMF p π y i a]

/-- Pairwise coordinate bias along `π i` in `condPMF p (seqRestriction π y)` equals the ratio of
projected marginal probabilities on `projPMF (seqSet (punctureSeq π i))ᶜ p`, unconditionally
without any positivity hypothesis on `p y`. -/
theorem coordBias_condPMF_seqRestriction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (i : Fin (t + 1)) (c d : ZMod (m (π i))) :
    let T := seqSet (punctureSeq π i)
    let ℓ := projPMF Tᶜ p
    let z : Hypergrid (fun j : (Tᶜ : Finset ι) ↦ m j.1) := fun j ↦ y j.1
    let i_bar : ↥(Tᶜ : Finset ι) := ⟨π i, mem_compl_seqSet_punctureSeq π i⟩
    let hi_stars : π i ∈ stars (seqRestriction π y) := mem_stars_seqRestriction π y i
    coordBias (condPMF p (seqRestriction π y)) ⟨π i, hi_stars⟩ c d =
      (ℓ.toProbDist (coordUpdate z i_bar c) - ℓ.toProbDist (coordUpdate z i_bar d)) /
        (ℓ.toProbDist (coordUpdate z i_bar c) + ℓ.toProbDist (coordUpdate z i_bar d)) := by
  intro T ℓ z i_bar hi_stars
  rcases eq_or_lt_of_le (subgridMass_nonneg p (seqRestriction π y)) with h0 | hpos
  · have h0' : subgridMass p (seqRestriction π y) = 0 := h0.symm
    rw [condPMF_of_subgridMass_eq_zero p h0', coordBias_uniform]
    have hc := toProbDist_projPMF_punctureSeq_eq_zero p π y i h0' c
    have hd := toProbDist_projPMF_punctureSeq_eq_zero p π y i h0' d
    dsimp only at hc hd
    rw [hc, hd, sub_self, zero_div]
  · rw [coordBias_def,
      coordMarginal_condPMF_seqRestriction p π y i hpos c,
      coordMarginal_condPMF_seqRestriction p π y i hpos d,
      ← sub_div, ← add_div, div_div_div_cancel_right₀ hpos.ne']

/-- Lower bound on `biasNormSq q` from summing `(coordBias q (f a) (c a) (d a))^2` over any
finite set indexed injectively via `f : α ↪ ι'`. -/
lemma sum_sq_coordBias_le_biasNormSq {ι' α : Type*} [Fintype ι'] {m' : ι' → ℕ}
    [∀ j, NeZero (m' j)] (q : PMF (Hypergrid m')) (U : Finset α) (f : α ↪ ι')
    (c d : ∀ a : α, ZMod (m' (f a))) :
    ∑ a ∈ U, (coordBias q (f a) (c a) (d a)) ^ 2 ≤ biasNormSq q := by
  have h1 : ∑ a ∈ U, (coordBias q (f a) (c a) (d a)) ^ 2 ≤
      ∑ a ∈ U, ∑ x : ZMod (m' (f a)), ∑ y : ZMod (m' (f a)), (coordBias q (f a) x y) ^ 2 := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun x : ZMod (m' (f a)) ↦ ∑ y : ZMod (m' (f a)), (coordBias q (f a) x y) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ (c a)))
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ (d a))
  refine h1.trans ?_
  rw [biasNormSq_def, ← Finset.sum_map U f
    (fun j ↦ ∑ x : ZMod (m' j), ∑ y : ZMod (m' j), (coordBias q j x y) ^ 2)]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Lower bound on `biasNormSq (condPMF p (seqRestriction π y))` by summing squared pairwise
biases at coordinates `π i` across `i : Fin (t + 1)`. -/
theorem sum_sq_coordBias_le_biasNormSq_seqRestriction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (c : ∀ i : Fin (t + 1), ZMod (m (π i))) :
    ∑ i : Fin (t + 1),
        (coordBias (condPMF p (seqRestriction π y)) ⟨π i, mem_stars_seqRestriction π y i⟩
          (c i) (y (π i))) ^ 2 ≤
      biasNormSq (condPMF p (seqRestriction π y)) := by
  let f : Fin (t + 1) ↪ stars (seqRestriction π y) :=
    ⟨fun i ↦ ⟨π i, mem_stars_seqRestriction π y i⟩,
      fun _ _ hab ↦ π.injective (congrArg Subtype.val hab)⟩
  exact sum_sq_coordBias_le_biasNormSq (condPMF p (seqRestriction π y)) univ f c
    (fun i ↦ y (π i))

end ConditionedMarginalAndBias

/-! ### 2. Directed graph to bias lower bound -/

section Lemma3_7

private lemma edgeWeight_le_two_abs_bias {ι_K : Type*} {K : ι_K → ℕ} (ℓ : PMF (Hypergrid K))
    (z w : Hypergrid K) :
    (1 / 2 : ℝ) * edgeWeight ℓ z w ≤
      |(ℓ.toProbDist w - ℓ.toProbDist z) / (ℓ.toProbDist w + ℓ.toProbDist z)| := by
  let a := ℓ.toProbDist w
  let b := ℓ.toProbDist z
  have ha : 0 ≤ a := ℓ.toProbDist_nonneg w
  have hb : 0 ≤ b := ℓ.toProbDist_nonneg z
  rw [edgeWeight_def]
  rcases (add_nonneg ha hb).eq_or_lt with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    change (1 / 2 : ℝ) * (|b - a| / max b a) ≤ |(a - b) / (a + b)|
    rw [ha0, hb0]; norm_num
  · have hmax_pos : 0 < max b a := by
      by_contra hle; push Not at hle
      have := le_max_left b a; have := le_max_right b a; linarith
    have hmax_sum : a + b ≤ 2 * max b a := by
      rw [max_comm]; linarith [le_max_left a b, le_max_right a b]
    change (1 / 2 : ℝ) * (|b - a| / max b a) ≤ |(a - b) / (a + b)|
    rw [abs_div, abs_of_pos hpos, abs_sub_comm b a]
    have heq : (1 / 2 : ℝ) * (|a - b| / max b a) = |a - b| / (2 * max b a) := by ring
    rw [heq]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hpos hmax_sum

/-- Directed-graph to coordinate-bias lower bound: any outgoing edge from
`y_{\overline{S(π_{-i})}}` along coordinate `π i` in `unevenDigraph` or `scaleDigraph κ`
witnesses a correspondingly large pairwise coordinate bias in `condPMF p (seqRestriction π y)`. -/
theorem lemma3_7 {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    {t : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι) (y : Hypergrid m)
    (i : Fin (t + 1)) (b : ZMod (m (π i))) :
    let m_max := maxSide m
    let T := seqSet (punctureSeq π i)
    let ℓ := projPMF Tᶜ p
    let z : Hypergrid (fun j : (Tᶜ : Finset ι) ↦ m j.1) := fun j ↦ y j.1
    let hi_compl : π i ∈ (Tᶜ : Finset ι) := mem_compl_seqSet_punctureSeq π i
    let i_bar : ↥(Tᶜ : Finset ι) := ⟨π i, hi_compl⟩
    let hi_stars : π i ∈ stars (seqRestriction π y) := mem_stars_seqRestriction π y i
    (@ite ℝ ((unevenDigraph m_max ℓ).Adj z (coordUpdate z i_bar b)) (Classical.propDecidable _)
      ((m_max : ℝ) / (2 * ((m_max : ℝ) + 1))) 0) +
    ∑' κ : ℕ, (@ite ℝ (1 ≤ κ ∧ (scaleDigraph m_max ℓ κ).Adj z (coordUpdate z i_bar b))
      (@instDecidableAnd _ _ (Nat.decLe 1 κ) (Classical.propDecidable _))
      (1 / (2 * (m_max : ℝ) ^ κ)) 0) ≤
      |coordBias (condPMF p (seqRestriction π y)) ⟨π i, hi_stars⟩ b (y (π i))| := by
  classical
  intro m_max T ℓ z hi_compl i_bar hi_stars
  have hbias := coordBias_condPMF_seqRestriction p π y i b (y (π i))
  have hz_upd : coordUpdate z i_bar (y (π i)) = z := by
    have heq : y (π i) = z i_bar := rfl
    rw [heq, coordUpdate_eq_self]
  dsimp only at hbias
  rw [hz_upd] at hbias
  rw [hbias]
  refine le_trans ?_ (edgeWeight_le_two_abs_bias ℓ z (coordUpdate z i_bar b))
  by_cases hu : (unevenDigraph m_max ℓ).Adj z (coordUpdate z i_bar b)
  · have h0 : ∀ κ : ℕ, (if 1 ≤ κ ∧ (scaleDigraph m_max ℓ κ).Adj z (coordUpdate z i_bar b)
        then 1 / (2 * (m_max : ℝ) ^ κ) else 0) = 0 := fun κ ↦
      ite_eq_right_iff.mpr fun ⟨_, hs⟩ ↦
        False.elim ((disjoint_unevenDigraph_scaleDigraph m_max ℓ κ).le_bot ⟨hu, hs⟩)
    simp_rw [h0, tsum_zero, add_zero]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    have hw := (isUnevenEdge_iff.mp (unevenDigraph_adj_iff.mp hu).1).2.2
    rw [show (m_max : ℝ) / (2 * ((m_max : ℝ) + 1)) =
        (1 / 2 : ℝ) * ((m_max : ℝ) / ((m_max : ℝ) + 1)) by
      rw [div_eq_mul_inv, mul_inv]; ring]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu, zero_add]
    by_cases hex : ∃ κ₀ : ℕ, 1 ≤ κ₀ ∧ (scaleDigraph m_max ℓ κ₀).Adj z (coordUpdate z i_bar b)
    · obtain ⟨κ₀, hκ₀1, hκ₀⟩ := hex
      have hsingle : (∑' κ : ℕ, (if 1 ≤ κ ∧ (scaleDigraph m_max ℓ κ).Adj z (coordUpdate z i_bar b)
          then 1 / (2 * (m_max : ℝ) ^ κ) else 0)) = 1 / (2 * (m_max : ℝ) ^ κ₀) := by
        rw [tsum_eq_single κ₀]
        · exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hκ₀1, hκ₀⟩ h
        · intro κ hne
          exact ite_eq_right_iff.mpr fun ⟨_, hκ⟩ ↦
            False.elim ((disjoint_scaleDigraph_of_ne m_max ℓ hne).le_bot ⟨hκ, hκ₀⟩)
      rw [hsingle]
      rw [scaleDigraph_adj_iff, scaleCleanGraph_adj_coordUpdate_iff] at hκ₀
      have hlow := (isScaleEdge_iff.mp hκ₀.2.1.2.1).2.2.1
      rw [show 1 / (2 * (m_max : ℝ) ^ κ₀) = (1 / 2 : ℝ) * (m_max : ℝ) ^ (-(κ₀ : ℤ)) by
        rw [zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv]; ring]
      exact mul_le_mul_of_nonneg_left hlow.le (by norm_num)
    · have h0 : ∀ κ : ℕ, (if 1 ≤ κ ∧ (scaleDigraph m_max ℓ κ).Adj z (coordUpdate z i_bar b)
          then 1 / (2 * (m_max : ℝ) ^ κ) else 0) = 0 := fun κ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨κ, h⟩ hex
      simp_rw [h0, tsum_zero]
      exact mul_nonneg (by norm_num) (edgeWeight_nonneg _ _ _)

end Lemma3_7

/-! ### 3. $t$-contributing pairs and double counting -/

section TContributingUnevenAndLemma3_9

/-- A pair `(τ, y)` is $t$-contributing in the uneven-edges case if the conditioned bias norm
`restrictedBiasNorm p (seqRestriction τ y)` is at least `(1 / maxSide m) * √(d / 32)`. -/
def IsTContributingUneven {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m)) (d : ℕ) (τ : CoordSeq t ι)
    (y : Hypergrid m) : Prop :=
  (1 / (maxSide m : ℝ)) * √((d : ℝ) / 32) ≤ restrictedBiasNorm p (seqRestriction τ y)

lemma isTContributingUneven_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m)) (d : ℕ) (τ : CoordSeq t ι)
    (y : Hypergrid m) :
    IsTContributingUneven p d τ y =
      ((1 / (maxSide m : ℝ)) * √((d : ℝ) / 32) ≤ restrictedBiasNorm p (seqRestriction τ y)) := by
  rfl

@[simp, grind =]
lemma isTContributingUneven_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} {p : PMF (Hypergrid m)} {d : ℕ} {τ : CoordSeq t ι}
    {y : Hypergrid m} :
    IsTContributingUneven p d τ y ↔
      (1 / (maxSide m : ℝ)) * √((d : ℝ) / 32) ≤ restrictedBiasNorm p (seqRestriction τ y) := by
  rfl

private noncomputable def fiberPairMass {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (i j : Fin (t + 1)) (a : ZMod (m (π i))) (b : ZMod (m (π j))) : ℝ :=
  ∑ x ∈ univ.filter (fun x : Hypergrid m ↦
      x (π i) = a ∧ x (π j) = b ∧ ∀ k : ι, k ∉ seqSet π → x k = y k),
    p.toProbDist x

private lemma fiberPairMass_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (i j : Fin (t + 1)) (a : ZMod (m (π i))) (b : ZMod (m (π j))) :
    0 ≤ fiberPairMass p π y i j a b :=
  Finset.sum_nonneg fun _ _ ↦ p.toProbDist_nonneg _

private lemma fiberPairMass_comm {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (i j : Fin (t + 1)) (a : ZMod (m (π i))) (b : ZMod (m (π j))) :
    fiberPairMass p π y i j a b = fiberPairMass p π y j i b a := by
  rw [fiberPairMass, fiberPairMass]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x; simp only [mem_filter, mem_univ, true_and]; tauto

private lemma fiberPairMass_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (hy : 0 < p.toProbDist y) (i j : Fin (t + 1)) :
    0 < fiberPairMass p π y i j (y (π i)) (y (π j)) := by
  rw [fiberPairMass]
  exact lt_of_lt_of_le hy (Finset.single_le_sum (f := p.toProbDist)
    (fun _ _ ↦ p.toProbDist_nonneg _) (mem_filter.mpr ⟨mem_univ y, rfl, rfl, fun _ _ ↦ rfl⟩))

private lemma matchesRestriction_punctureSeq_self {ι : Type*} [DecidableEq ι]
    {m : ι → ℕ} {t : ℕ} (π : CoordSeq (t + 1) ι) (y : Hypergrid m) (j : Fin (t + 1)) :
    MatchesRestriction (seqRestriction (punctureSeq π j) y) y := by
  rw [matchesRestriction_iff]
  intro k c hkc
  rw [seqRestriction_def, mkRestriction_apply] at hkc
  by_cases hk : k ∈ seqSet (punctureSeq π j)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h] at hkc; cases hkc
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, Option.some.injEq] at hkc; exact hkc

private lemma coordMarginal_condPMF_punctureSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (hy : 0 < p.toProbDist y) {i j : Fin (t + 1)} (hij : i ≠ j)
    (a : ZMod (m (π i))) :
    coordMarginal (condPMF p (seqRestriction (punctureSeq π j) y))
        ⟨π i, mem_stars_seqRestriction_punctureSeq π y hij⟩ a =
      fiberPairMass p π y i j a (y (π j)) /
        subgridMass p (seqRestriction (punctureSeq π j) y) := by
  have hmass_pos := subgridMass_pos_of_matches p (matchesRestriction_punctureSeq_self π y j) hy
  rw [coordMarginal_eq_sum_filter]
  simp_rw [toProbDist_condPMF_of_pos p hmass_pos]
  rw [← Finset.sum_div]
  congr 1
  rw [fiberPairMass]
  refine Finset.sum_bij
    (fun v _ ↦ extendRestriction (seqRestriction (punctureSeq π j) y) v) ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_filter] at hv ⊢
    refine ⟨mem_univ _, ?_, ?_, ?_⟩
    · exact (extendRestriction_mem_stars _ v
        ⟨π i, mem_stars_seqRestriction_punctureSeq π y hij⟩).trans hv.2
    · have hj_not : π j ∉ seqSet (punctureSeq π j) := by
        rw [seqSet_punctureSeq]; exact Finset.notMem_erase _ _
      have hsome : seqRestriction (punctureSeq π j) y (π j) = some (y (π j)) := by
        rw [seqRestriction_def, mkRestriction_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj_not]
      exact extendRestriction_eq_some _ v hsome
    · intro k hk
      have hk_not : k ∉ seqSet (punctureSeq π j) := fun hm ↦
        hk (by rw [seqSet_punctureSeq] at hm; exact (Finset.mem_erase.mp hm).2)
      have hsome : seqRestriction (punctureSeq π j) y k = some (y k) := by
        rw [seqRestriction_def, mkRestriction_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hk_not]
      exact extendRestriction_eq_some _ v hsome
  · exact fun _ _ _ _ heq ↦ extendRestriction_injective (seqRestriction (punctureSeq π j) y) heq
  · intro x hx
    rw [mem_filter] at hx
    have hx_match : MatchesRestriction (seqRestriction (punctureSeq π j) y) x := by
      rw [matchesRestriction_iff]
      intro k c hkc
      rw [seqRestriction_def, mkRestriction_apply, seqSet_punctureSeq] at hkc
      by_cases hk : k ∈ (seqSet π).erase (π j)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h] at hkc; cases hkc
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, Option.some.injEq] at hkc
        rw [Finset.mem_erase, not_and_or] at hk
        rcases hk with hk_ne | hk_not
        · have hkj : k = π j := by push Not at hk_ne; exact hk_ne
          subst hkj; exact hx.2.2.1.trans hkc
        · exact (hx.2.2.2 k hk_not).trans hkc
    exact ⟨fun k ↦ x k.1, mem_filter.mpr ⟨mem_univ _, hx.2.1⟩, extendRestriction_proj hx_match⟩
  · intro _ _; rfl

private lemma coordBias_condPMF_punctureSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (hy : 0 < p.toProbDist y) {i j : Fin (t + 1)} (hij : i ≠ j)
    (c : ZMod (m (π i))) :
    coordBias (condPMF p (seqRestriction (punctureSeq π j) y))
        ⟨π i, mem_stars_seqRestriction_punctureSeq π y hij⟩ c (y (π i)) =
      (fiberPairMass p π y i j c (y (π j)) - fiberPairMass p π y i j (y (π i)) (y (π j))) /
        (fiberPairMass p π y i j c (y (π j)) + fiberPairMass p π y i j (y (π i)) (y (π j))) := by
  have hmass_ne : subgridMass p (seqRestriction (punctureSeq π j) y) ≠ 0 :=
    (subgridMass_pos_of_matches p (matchesRestriction_punctureSeq_self π y j) hy).ne'
  rw [coordBias_def, coordMarginal_condPMF_punctureSeq p π y hy hij c,
    coordMarginal_condPMF_punctureSeq p π y hy hij (y (π i)),
    ← sub_div, ← add_div, div_div_div_cancel_right₀ hmass_ne]

private lemma toProbDist_projPMF_punctureSeq_eq_sum_fiberPairMass {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ι → ℕ} [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m))
    (π : CoordSeq (t + 1) ι) (y : Hypergrid m) (i j : Fin (t + 1)) (a : ZMod (m (π i))) :
    let T := seqSet (punctureSeq π i)
    let z : Hypergrid (fun k : (Tᶜ : Finset ι) ↦ m k.1) := fun k ↦ y k.1
    let i_bar : ↥(Tᶜ : Finset ι) := ⟨π i, mem_compl_seqSet_punctureSeq π i⟩
    (projPMF Tᶜ p).toProbDist (coordUpdate z i_bar a) =
      ∑ c : ZMod (m (π j)), fiberPairMass p π y i j a c := by
  intro T z i_bar
  rw [toProbDist_projPMF]
  have hfilt : univ.filter (fun x : Hypergrid m ↦
      (fun k : (Tᶜ : Finset ι) ↦ x k.1) = coordUpdate z i_bar a) =
      univ.filter (fun x : Hypergrid m ↦ x (π i) = a ∧ ∀ k : ι, k ∉ seqSet π → x k = y k) := by
    ext x; simp only [mem_filter, mem_univ, true_and]; constructor
    · intro hx
      refine ⟨?_, fun k hk ↦ ?_⟩
      · have h1 := congrFun hx i_bar
        rwa [coordUpdate_same] at h1
      · have hk_ne : k ≠ π i := fun h ↦ hk (h ▸ (mem_seqSet_iff π (π i)).mpr ⟨i, rfl⟩)
        have hk_compl : k ∈ (Tᶜ : Finset ι) := by
          rw [Finset.mem_compl]; dsimp only [T]; rw [seqSet_punctureSeq]
          exact fun hm ↦ hk (Finset.mem_erase.mp hm).2
        have hk_ne_bar : (⟨k, hk_compl⟩ : ↥(Tᶜ : Finset ι)) ≠ i_bar :=
          fun h ↦ hk_ne (congrArg Subtype.val h)
        have h1 := congrFun hx ⟨k, hk_compl⟩
        rwa [coordUpdate_of_ne z a hk_ne_bar] at h1
    · rintro ⟨hxi, hrest⟩
      ext ⟨k, hk⟩
      by_cases hki : (⟨k, hk⟩ : ↥(Tᶜ : Finset ι)) = i_bar
      · have hkeq : k = π i := congrArg Subtype.val hki
        subst hkeq; rw [coordUpdate_same]; exact hxi
      · have hkne : k ≠ π i := fun h ↦ hki (Subtype.ext h)
        have hk_not_S : k ∉ seqSet π := fun hmem ↦ (Finset.mem_compl.mp hk)
          (by dsimp only [T]; rw [seqSet_punctureSeq]; exact Finset.mem_erase.mpr ⟨hkne, hmem⟩)
        rw [coordUpdate_of_ne z a hki]; exact hrest k hk_not_S
  rw [hfilt]
  simp_rw [fiberPairMass]
  have hpart : univ.filter (fun x : Hypergrid m ↦
      x (π i) = a ∧ ∀ k : ι, k ∉ seqSet π → x k = y k) =
      (univ : Finset (ZMod (m (π j)))).biUnion fun c ↦
        univ.filter (fun x : Hypergrid m ↦
          x (π i) = a ∧ x (π j) = c ∧ ∀ k : ι, k ∉ seqSet π → x k = y k) := by
    ext x; simp only [mem_filter, mem_univ, mem_biUnion, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x (π j), h1, rfl, h2⟩, fun ⟨_, h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [hpart, Finset.sum_biUnion]
  intro c₁ _ c₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_filter] at hx₁ hx₂
  exact hne (hx₁.2.2.1.symm.trans hx₂.2.2.1)

private lemma ratio_bounds_of_abs_bias_lt {A γ m_max : ℝ} (hA : 0 ≤ A) (hγ : 0 < γ)
    (hm : 2 ≤ m_max) (hlt : |(A - γ) / (A + γ)| < 1 / (4 * m_max)) :
    γ * (4 * m_max - 1) / (4 * m_max + 1) < A ∧
      A < γ * (4 * m_max + 1) / (4 * m_max - 1) := by
  have hm4_pos : 0 < 4 * m_max := by linarith
  have h4mp_pos : 0 < 4 * m_max + 1 := by linarith
  have h4mm_pos : 0 < 4 * m_max - 1 := by linarith
  have hden_pos : 0 < A + γ := by linarith
  rw [abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos] at hlt
  have hmul : |A - γ| * (4 * m_max) < A + γ := by
    have h1 := mul_lt_mul_of_pos_right hlt hm4_pos
    have h2 : 1 / (4 * m_max) * (A + γ) * (4 * m_max) = A + γ := by field_simp [hm4_pos.ne']
    linarith
  rw [← abs_of_pos hm4_pos, ← abs_mul, sub_mul, abs_lt] at hmul
  have h1 : (4 * m_max - 1) * γ < (4 * m_max + 1) * A := by linarith [hmul.1]
  have h2 : (4 * m_max - 1) * A < (4 * m_max + 1) * γ := by linarith [hmul.2]
  refine ⟨(div_lt_iff₀ h4mp_pos).mpr ?_, (lt_div_iff₀ h4mm_pos).mpr ?_⟩
  · linarith
  · linarith

/-- Helper claim for Lemma 3.9, stated for arbitrary distinct indices
`i ≠ j` in `Fin (t + 1)` (fixing the paper's `[d+1]` index range typo). -/
theorem claim3_9Helper {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    {t : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι) (y : Hypergrid m)
    (hy_pos : 0 < p.toProbDist y) {i j : Fin (t + 1)} (hij : i ≠ j)
    (b_i : ZMod (m (π i)))
    (hbi : (unevenDigraph (maxSide m) (projPMF (seqSet (punctureSeq π i))ᶜ p)).Adj
      (fun k : ↥((seqSet (punctureSeq π i))ᶜ : Finset ι) ↦ y k.1)
      (coordUpdate (fun k : ↥((seqSet (punctureSeq π i))ᶜ : Finset ι) ↦ y k.1)
        ⟨π i, mem_compl_seqSet_punctureSeq π i⟩ b_i)) :
    let m_max := maxSide m
    (∃ c_i : ZMod (m (π i)),
      (1 : ℝ) / (4 * (m_max : ℝ)) ≤
        |coordBias (condPMF p (seqRestriction (punctureSeq π j) y))
          ⟨π i, mem_stars_seqRestriction_punctureSeq π y hij⟩ c_i (y (π i))|) ∨
    (∃ c_j : ZMod (m (π j)),
      (1 : ℝ) / (4 * (m_max : ℝ)) ≤
        |coordBias (condPMF p (seqRestriction (punctureSeq π i) y))
          ⟨π j, mem_stars_seqRestriction_punctureSeq π y hij.symm⟩ c_j (y (π j))|) := by
  intro m_max
  by_contra hcon
  push Not at hcon
  rcases hcon with ⟨h_i, h_j⟩
  let γ := fiberPairMass p π y i j (y (π i)) (y (π j))
  have hγ_pos : 0 < γ := fiberPairMass_pos p π y hy_pos i j
  have hm_real : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast two_le_maxSide m
  have hi_bounds (c_i : ZMod (m (π i))) :
      γ * (4 * (m_max : ℝ) - 1) / (4 * (m_max : ℝ) + 1) <
        fiberPairMass p π y i j c_i (y (π j)) := by
    have hlt := h_i c_i
    rw [coordBias_condPMF_punctureSeq p π y hy_pos hij c_i] at hlt
    exact (ratio_bounds_of_abs_bias_lt (fiberPairMass_nonneg p π y i j c_i (y (π j))) hγ_pos
      hm_real hlt).1
  have hj_bounds (c_j : ZMod (m (π j))) :
      fiberPairMass p π y i j (y (π i)) c_j <
        γ * (4 * (m_max : ℝ) + 1) / (4 * (m_max : ℝ) - 1) := by
    have hlt := h_j c_j
    rw [coordBias_condPMF_punctureSeq p π y hy_pos hij.symm c_j] at hlt
    rw [fiberPairMass_comm p π y j i c_j (y (π i)),
      fiberPairMass_comm p π y j i (y (π j)) (y (π i))] at hlt
    exact (ratio_bounds_of_abs_bias_lt (fiberPairMass_nonneg p π y i j (y (π i)) c_j) hγ_pos
      hm_real hlt).2
  let T_i := seqSet (punctureSeq π i)
  let ℓ_i := projPMF T_iᶜ p
  let z_i : Hypergrid (fun k : (T_iᶜ : Finset ι) ↦ m k.1) := fun k ↦ y k.1
  let i_bar : ↥(T_iᶜ : Finset ι) := ⟨π i, mem_compl_seqSet_punctureSeq π i⟩
  have hbi_lb : γ * (4 * (m_max : ℝ) - 1) / (4 * (m_max : ℝ) + 1) <
      ℓ_i.toProbDist (coordUpdate z_i i_bar b_i) := by
    have hsum_eq := toProbDist_projPMF_punctureSeq_eq_sum_fiberPairMass p π y i j b_i
    have hsingle := Finset.single_le_sum (f := fun c ↦ fiberPairMass p π y i j b_i c)
      (fun c _ ↦ fiberPairMass_nonneg p π y i j b_i c) (mem_univ (y (π j)))
    exact (hi_bounds b_i).trans_le (hsingle.trans_eq hsum_eq.symm)
  have hzi_ub : ℓ_i.toProbDist z_i ≤
      γ * (1 + ((m_max : ℝ) - 1) * (4 * (m_max : ℝ) + 1) / (4 * (m_max : ℝ) - 1)) := by
    have hz_eq : coordUpdate z_i i_bar (y (π i)) = z_i := by
      have heq : y (π i) = z_i i_bar := rfl; rw [heq, coordUpdate_eq_self]
    have hsum_eq := toProbDist_projPMF_punctureSeq_eq_sum_fiberPairMass p π y i j (y (π i))
    dsimp only at hsum_eq
    rw [hz_eq] at hsum_eq
    rw [hsum_eq, ← Finset.add_sum_erase univ _ (mem_univ (y (π j)))]
    have hrest : ∑ c ∈ univ.erase (y (π j)), fiberPairMass p π y i j (y (π i)) c ≤
        ((m (π j) - 1 : ℕ) : ℝ) * (γ * (4 * (m_max : ℝ) + 1) / (4 * (m_max : ℝ) - 1)) := by
      calc ∑ c ∈ univ.erase (y (π j)), fiberPairMass p π y i j (y (π i)) c
          ≤ ∑ _c ∈ univ.erase (y (π j)), γ * (4 * (m_max : ℝ) + 1) / (4 * (m_max : ℝ) - 1) :=
            Finset.sum_le_sum fun c _ ↦ (hj_bounds c).le
        _ = ((m (π j) - 1 : ℕ) : ℝ) * (γ * (4 * (m_max : ℝ) + 1) / (4 * (m_max : ℝ) - 1)) := by
            simp [Finset.card_erase_of_mem, ZMod.card]
    have hcard_le : ((m (π j) - 1 : ℕ) : ℝ) ≤ (m_max : ℝ) - 1 := by
      have h2 : ((m (π j) - 1 : ℕ) : ℝ) ≤ ((m_max - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_right (le_maxSide m (π j)) 1
      rwa [Nat.cast_sub (by have := two_le_maxSide m; omega : 1 ≤ m_max), Nat.cast_one] at h2
    have hr_nn : 0 ≤ γ * (4 * (m_max : ℝ) + 1) / (4 * (m_max : ℝ) - 1) := by
      have : 0 < 4 * (m_max : ℝ) - 1 := by linarith
      positivity
    have hmul := mul_le_mul_of_nonneg_right hcard_le hr_nn
    change γ + _ ≤ _
    linarith [show γ * (1 + ((m_max : ℝ) - 1) * (4 * (m_max : ℝ) + 1) / (4 * (m_max : ℝ) - 1)) =
      γ + ((m_max : ℝ) - 1) * (γ * (4 * (m_max : ℝ) + 1) / (4 * (m_max : ℝ) - 1)) by ring]
  have huneven :
      ((m_max : ℝ) + 1) * ℓ_i.toProbDist (coordUpdate z_i i_bar b_i) ≤ ℓ_i.toProbDist z_i := by
    rw [unevenDigraph_adj_iff] at hbi
    have hlt := hbi.2
    have hw := (isUnevenEdge_iff.mp hbi.1).2.2
    have hz_pos : 0 < ℓ_i.toProbDist z_i := lt_of_le_of_lt (ℓ_i.toProbDist_nonneg _) hlt
    rw [edgeWeight_def, max_eq_left hlt.le, abs_of_pos (sub_pos.mpr hlt)] at hw
    have hmul := (div_le_div_iff₀ (by positivity : (0 : ℝ) < (m_max : ℝ) + 1) hz_pos).mp hw
    nlinarith
  have h4mp : 0 < 4 * (m_max : ℝ) + 1 := by linarith
  have h4mm : 0 < 4 * (m_max : ℝ) - 1 := by linarith
  have hcomb : γ * ((m_max : ℝ) + 1) * (4 * (m_max : ℝ) - 1) / (4 * (m_max : ℝ) + 1) <
      γ * (1 + ((m_max : ℝ) - 1) * (4 * (m_max : ℝ) + 1) / (4 * (m_max : ℝ) - 1)) := by
    have h1 := mul_lt_mul_of_pos_left hbi_lb (by positivity : (0 : ℝ) < (m_max : ℝ) + 1)
    linarith [h1.trans_le (huneven.trans hzi_ub),
      show ((m_max : ℝ) + 1) * (γ * (4 * (m_max : ℝ) - 1) / (4 * (m_max : ℝ) + 1)) =
        γ * ((m_max : ℝ) + 1) * (4 * (m_max : ℝ) - 1) / (4 * (m_max : ℝ) + 1) by ring]
  have hcleared : γ * ((m_max : ℝ) + 1) * (4 * (m_max : ℝ) - 1) ^ 2 <
      γ * (4 * (m_max : ℝ) + 1) *
        ((4 * (m_max : ℝ) - 1) + ((m_max : ℝ) - 1) * (4 * (m_max : ℝ) + 1)) := by
    have hmul := mul_lt_mul_of_pos_right hcomb (mul_pos h4mp h4mm)
    have hidL : (γ * ((m_max : ℝ) + 1) * (4 * (m_max : ℝ) - 1) / (4 * (m_max : ℝ) + 1)) *
        ((4 * (m_max : ℝ) + 1) * (4 * (m_max : ℝ) - 1)) =
        γ * ((m_max : ℝ) + 1) * (4 * (m_max : ℝ) - 1) ^ 2 := by
      calc _ = (γ * ((m_max : ℝ) + 1) * (4 * (m_max : ℝ) - 1) / (4 * (m_max : ℝ) + 1) *
              (4 * (m_max : ℝ) + 1)) * (4 * (m_max : ℝ) - 1) := by ring
        _ = (γ * ((m_max : ℝ) + 1) * (4 * (m_max : ℝ) - 1)) * (4 * (m_max : ℝ) - 1) := by
            rw [div_mul_cancel₀ _ h4mp.ne']
        _ = _ := by ring
    have hidR : (γ * (1 + ((m_max : ℝ) - 1) * (4 * (m_max : ℝ) + 1) / (4 * (m_max : ℝ) - 1))) *
        ((4 * (m_max : ℝ) + 1) * (4 * (m_max : ℝ) - 1)) =
        γ * (4 * (m_max : ℝ) + 1) *
          ((4 * (m_max : ℝ) - 1) + ((m_max : ℝ) - 1) * (4 * (m_max : ℝ) + 1)) := by
      calc _ = γ * (4 * (m_max : ℝ) + 1) * ((4 * (m_max : ℝ) - 1) +
              ((m_max : ℝ) - 1) * (4 * (m_max : ℝ) + 1) / (4 * (m_max : ℝ) - 1) *
              (4 * (m_max : ℝ) - 1)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ h4mm.ne']
    linarith
  have hid3 : ((m_max : ℝ) + 1) * (4 * (m_max : ℝ) - 1) ^ 2 -
      (4 * (m_max : ℝ) + 1) *
        ((4 * (m_max : ℝ) - 1) + ((m_max : ℝ) - 1) * (4 * (m_max : ℝ) + 1)) = 3 := by ring
  have hdiff : γ * (((m_max : ℝ) + 1) * (4 * (m_max : ℝ) - 1) ^ 2 -
      (4 * (m_max : ℝ) + 1) *
        ((4 * (m_max : ℝ) - 1) + ((m_max : ℝ) - 1) * (4 * (m_max : ℝ) + 1))) < 0 := by linarith
  rw [hid3] at hdiff; linarith

/-- Double-counting lemma: if at least `d + 1` indices `k ∈ S` each witness
an outgoing uneven edge along `π k` at `y`, then at least one `k ∈ S` makes `(punctureSeq π k, y)`
`t`-contributing. -/
theorem lemma3_9 {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    {t d : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι) (y : Hypergrid m)
    (hy_pos : 0 < p.toProbDist y) (S : Finset (Fin (t + 1))) (hS : d + 1 ≤ S.card)
    (huneven : ∀ k ∈ S, ∃ b : ZMod (m (π k)),
      (unevenDigraph (maxSide m) (projPMF (seqSet (punctureSeq π k))ᶜ p)).Adj
        (fun j : ↥((seqSet (punctureSeq π k))ᶜ : Finset ι) ↦ y j.1)
        (coordUpdate (fun j : ↥((seqSet (punctureSeq π k))ᶜ : Finset ι) ↦ y j.1)
          ⟨π k, mem_compl_seqSet_punctureSeq π k⟩ b)) :
    ∃ k ∈ S, IsTContributingUneven p d (punctureSeq π k) y := by
  classical
  have hm_real : (2 : ℝ) ≤ (maxSide m : ℝ) := by exact_mod_cast two_le_maxSide m
  have hm_pos : (0 : ℝ) < (maxSide m : ℝ) := by linarith
  let P (k r : Fin (t + 1)) : Prop :=
    ∃ (hkr : k ≠ r) (c : ZMod (m (π r))),
      (1 : ℝ) / (4 * (maxSide m : ℝ)) ≤
        |coordBias (condPMF p (seqRestriction (punctureSeq π k) y))
          ⟨π r, mem_stars_seqRestriction_punctureSeq π y hkr.symm⟩ c (y (π r))|
  let I (k r : Fin (t + 1)) : ℕ := if P k r then 1 else 0
  have hoff_pair : ∀ q ∈ S.offDiag, 1 ≤ I q.1 q.2 + I q.2 q.1 := by
    rintro ⟨i, j⟩ hq
    rw [Finset.mem_offDiag] at hq
    rcases huneven i hq.1 with ⟨b_i, hbi⟩
    rcases claim3_9Helper p π y hy_pos hq.2.2 b_i hbi with ⟨c_i, hci⟩ | ⟨c_j, hcj⟩
    · have hI : I j i = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨hq.2.2.symm, c_i, hci⟩ h
      dsimp only; omega
    · have hI : I i j = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ⟨hq.2.2, c_j, hcj⟩ h
      dsimp only; omega
  have hsum_off : S.offDiag.card ≤ 2 * ∑ q ∈ S.offDiag, I q.1 q.2 := by
    have h1 : S.offDiag.card ≤ ∑ q ∈ S.offDiag, (I q.1 q.2 + I q.2 q.1) :=
      (Finset.sum_le_sum hoff_pair).trans_eq' (by simp)
    have hswap : ∑ q ∈ S.offDiag, I q.2 q.1 = ∑ q ∈ S.offDiag, I q.1 q.2 := by
      refine Finset.sum_bij (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_ ?_
      · intro q hq; rw [Finset.mem_offDiag] at hq ⊢; exact ⟨hq.2.1, hq.1, hq.2.2.symm⟩
      · intro q₁ _ q₂ _ heq; ext <;> simp_all [Prod.ext_iff]
      · intro q hq; rw [Finset.mem_offDiag] at hq
        exact ⟨(q.2, q.1), Finset.mem_offDiag.mpr ⟨hq.2.1, hq.1, hq.2.2.symm⟩, rfl⟩
      · intro _ _; rfl
    rw [Finset.sum_add_distrib, hswap, ← two_mul] at h1
    exact h1
  let deg (k : Fin (t + 1)) : ℕ := ((S.erase k).filter (fun r ↦ P k r)).card
  have hsum_deg : ∑ q ∈ S.offDiag, I q.1 q.2 = ∑ k ∈ S, deg k := by
    have hpart : S.offDiag = S.biUnion (fun k ↦ (S.erase k).map
        ⟨fun r ↦ (k, r), fun _ _ h ↦ congrArg Prod.snd h⟩) := by
      ext ⟨k, r⟩
      simp only [Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_map, Finset.mem_erase]
      constructor
      · rintro ⟨hk, hr, hkr⟩; exact ⟨k, hk, r, ⟨hkr.symm, hr⟩, rfl⟩
      · rintro ⟨k', hk', r', ⟨hrk', hr'⟩, heq⟩
        have hk1 : k' = k := congrArg Prod.fst heq
        have hr1 : r' = r := congrArg Prod.snd heq
        subst hk1; subst hr1; exact ⟨hk', hr', hrk'.symm⟩
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_map]
      change ∑ r ∈ S.erase k, I k r = deg k
      dsimp only [deg, I]
      rw [Finset.sum_boole, Nat.cast_id]
    · intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨a, b⟩ h₁ h₂
      simp only [Finset.mem_map] at h₁ h₂
      rcases h₁ with ⟨_, _, heq₁⟩; rcases h₂ with ⟨_, _, heq₂⟩
      have h1 : k₁ = a := congrArg Prod.fst heq₁
      have h2 : k₂ = a := congrArg Prod.fst heq₂
      exact hne (h1.trans h2.symm)
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hcard_mul : (S.card : ℝ) * (d : ℝ) ≤ 2 * ∑ k ∈ S, (deg k : ℝ) := by
    have h1 : S.card * d ≤ S.offDiag.card := by
      rw [Finset.offDiag_card, ← Nat.mul_sub_one]
      exact Nat.mul_le_mul_left S.card (by omega)
    exact_mod_cast h1.trans (hsum_off.trans_eq (by rw [hsum_deg]))
  obtain ⟨k, hkS, hk_deg⟩ : ∃ k ∈ S, (d : ℝ) / 2 ≤ (deg k : ℝ) := by
    by_contra hall; push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty hS_ne hall
    simp only [Finset.sum_const, nsmul_eq_mul] at hlt; linarith
  refine ⟨k, hkS, ?_⟩
  rw [isTContributingUneven_iff, restrictedBiasNorm_def, biasNorm_def]
  let U := (S.erase k).filter (fun r ↦ P k r)
  have hU_card : (U.card : ℝ) = (deg k : ℝ) := rfl
  have hwitness : ∀ r ∈ U, ∃ (hkr : k ≠ r) (c : ZMod (m (π r))),
      (1 : ℝ) / (4 * (maxSide m : ℝ)) ≤
        |coordBias (condPMF p (seqRestriction (punctureSeq π k) y))
          ⟨π r, mem_stars_seqRestriction_punctureSeq π y hkr.symm⟩ c (y (π r))| :=
    fun r hr ↦ (Finset.mem_filter.mp hr).2
  choose hkr c hcb using hwitness
  let emb : ↥U ↪ stars (seqRestriction (punctureSeq π k) y) :=
    ⟨fun r ↦ ⟨π r.1, mem_stars_seqRestriction_punctureSeq π y (hkr r.1 r.2).symm⟩,
      fun _ _ heq ↦ Subtype.ext (π.injective (congrArg Subtype.val heq))⟩
  have hsq_sum : (deg k : ℝ) * ((1 : ℝ) / (4 * (maxSide m : ℝ))) ^ 2 ≤
      biasNormSq (condPMF p (seqRestriction (punctureSeq π k) y)) := by
    calc (deg k : ℝ) * ((1 : ℝ) / (4 * (maxSide m : ℝ))) ^ 2
        = ∑ _r : ↥U, ((1 : ℝ) / (4 * (maxSide m : ℝ))) ^ 2 := by
          simp [hU_card, Finset.sum_const]
      _ ≤ ∑ r : ↥U,
            (coordBias (condPMF p (seqRestriction (punctureSeq π k) y))
              (emb r) (c r.1 r.2) (y (π r.1))) ^ 2 :=
          Finset.sum_le_sum fun r _ ↦
            (pow_le_pow_left₀ (by positivity) (hcb r.1 r.2) 2).trans_eq (sq_abs _)
      _ ≤ biasNormSq (condPMF p (seqRestriction (punctureSeq π k) y)) :=
          sum_sq_coordBias_le_biasNormSq (condPMF p (seqRestriction (punctureSeq π k) y))
            univ emb (fun r ↦ c r.1 r.2) (fun r ↦ y (π r.1))
  have hsq_goal : ((1 / (maxSide m : ℝ)) * √((d : ℝ) / 32)) ^ 2 ≤
      biasNormSq (condPMF p (seqRestriction (punctureSeq π k) y)) := by
    calc ((1 / (maxSide m : ℝ)) * √((d : ℝ) / 32)) ^ 2
        = ((d : ℝ) / 2) * ((1 : ℝ) / (4 * (maxSide m : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ (deg k : ℝ) * ((1 : ℝ) / (4 * (maxSide m : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right hk_deg (by positivity)
      _ ≤ biasNormSq (condPMF p (seqRestriction (punctureSeq π k) y)) := hsq_sum
  exact (Real.sqrt_sq (mul_nonneg (by positivity) (Real.sqrt_nonneg _))).symm.trans_le
    (Real.sqrt_le_sqrt hsq_goal)

end TContributingUnevenAndLemma3_9

/-! ### 4. Punctured sequence expectation bridge and Case 1 -/

section PuncturedExpectationAndCase1

private lemma expectPMF_sum {α β : Type*} [Fintype α] (p : PMF α) (s : Finset β)
    (f : β → α → ℝ) :
    expectPMF p (fun a ↦ ∑ b ∈ s, f b a) = ∑ b ∈ s, expectPMF p (f b) := by
  simp only [expectPMF_def, Finset.mul_sum]; exact Finset.sum_comm

private def punctureFiberEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (τ : CoordSeq t ι) (i : Fin (t + 1)) :
    {π : CoordSeq (t + 1) ι // punctureSeq π i = τ} ≃ ↥((seqSet τ)ᶜ : Finset ι) where
  toFun p := ⟨p.1 i, by have h := mem_compl_seqSet_punctureSeq p.1 i; rw [p.2] at h; exact h⟩
  invFun a :=
    ⟨⟨@Fin.insertNth t (fun _ ↦ ι) i a.1 τ, by
      intro x y hxy
      by_cases hxi : x = i <;> by_cases hyi : y = i
      · rw [hxi, hyi]
      · exfalso; obtain ⟨jy, rfl⟩ := Fin.exists_succAbove_eq hyi; subst hxi
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hxy
        exact (Finset.mem_compl.mp a.2) ((mem_seqSet_iff τ a.1).mpr ⟨jy, hxy.symm⟩)
      · exfalso; obtain ⟨jx, rfl⟩ := Fin.exists_succAbove_eq hxi; subst hyi
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hxy
        exact (Finset.mem_compl.mp a.2) ((mem_seqSet_iff τ a.1).mpr ⟨jx, hxy⟩)
      · obtain ⟨jx, rfl⟩ := Fin.exists_succAbove_eq hxi
        obtain ⟨jy, rfl⟩ := Fin.exists_succAbove_eq hyi
        simp only [Fin.insertNth_apply_succAbove] at hxy
        rw [τ.injective hxy]⟩, by
      ext j; rw [punctureSeq_apply]; exact @Fin.insertNth_apply_succAbove t (fun _ ↦ ι) i a.1 τ j⟩
  left_inv p := by
    apply Subtype.ext; ext x
    by_cases hxi : x = i
    · subst hxi; exact @Fin.insertNth_apply_same t (fun _ ↦ ι) x (p.1 x) τ
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxi
      change @Fin.insertNth t (fun _ ↦ ι) i (p.1 i) τ (i.succAbove j) = p.1 (i.succAbove j)
      have hp := congrArg (fun σ ↦ σ j) p.2
      rw [Fin.insertNth_apply_succAbove, ← hp, punctureSeq_apply]
  right_inv a := by apply Subtype.ext; exact @Fin.insertNth_apply_same t (fun _ ↦ ι) i a.1 τ

/-- Expectation over a uniformly random `(t + 1)`-sequence `π ~ uniformSeqPMF (t + 1) ht`
decomposes into sampling `τ = punctureSeq π i ~ uniformSeqPMF t` followed by a uniform coordinate
`j ∈ (seqSet τ)ᶜ`. -/
theorem expectPMF_uniformSeqPMF_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℕ} (ht : t + 1 ≤ Fintype.card ι) (i : Fin (t + 1)) (f : CoordSeq t ι → ι → ℝ) :
    expectPMF (uniformSeqPMF (t + 1) ht) (fun π ↦ f (punctureSeq π i) (π i)) =
      expectPMF (uniformSeqPMF t (Nat.le_of_succ_le ht)) (fun τ ↦
        ((Fintype.card ι - t : ℕ) : ℝ)⁻¹ * ∑ j ∈ (seqSet τ)ᶜ, f τ j) := by
  rw [expectPMF_def, expectPMF_def]
  simp_rw [toProbDist_uniformSeqPMF]
  rw [← Finset.sum_fiberwise univ (fun π ↦ punctureSeq π i)]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hfib : ∑ π ∈ univ.filter (fun π : CoordSeq (t + 1) ι ↦ punctureSeq π i = τ),
      ((Fintype.card ι).descFactorial (t + 1) : ℝ)⁻¹ * f (punctureSeq π i) (π i) =
      ∑ j ∈ (seqSet τ)ᶜ, ((Fintype.card ι).descFactorial (t + 1) : ℝ)⁻¹ * f τ j := by
    refine Finset.sum_bij (fun π _ ↦ π i) ?_ ?_ ?_ ?_
    · intro π hπ
      have hp : punctureSeq π i = τ := (mem_filter.mp hπ).2
      have h := mem_compl_seqSet_punctureSeq π i
      rwa [hp] at h
    · intro π₁ hπ₁ π₂ hπ₂ heq
      have hp₁ : punctureSeq π₁ i = τ := (mem_filter.mp hπ₁).2
      have hp₂ : punctureSeq π₂ i = τ := (mem_filter.mp hπ₂).2
      have hinj : (punctureFiberEquiv τ i) ⟨π₁, hp₁⟩ = (punctureFiberEquiv τ i) ⟨π₂, hp₂⟩ :=
        Subtype.ext heq
      exact congrArg Subtype.val ((punctureFiberEquiv τ i).injective hinj)
    · intro a ha
      let p := (punctureFiberEquiv τ i).symm ⟨a, ha⟩
      refine ⟨p.1, mem_filter.mpr ⟨mem_univ _, p.2⟩, ?_⟩
      exact congrArg Subtype.val ((punctureFiberEquiv τ i).apply_symm_apply ⟨a, ha⟩)
    · intro π hπ
      rw [(mem_filter.mp hπ).2]
  rw [hfib, ← Finset.mul_sum, Nat.descFactorial_succ, Nat.cast_mul, mul_inv,
    mul_comm ((Fintype.card ι - t : ℕ) : ℝ)⁻¹]
  ring

/-- Expectation over `(π, y) ~ seqRestrictionPMF (t + 1) ht p` of a function of
`(seqSet (punctureSeq π i), π i, y|_{Tᶜ})` decomposes into `T ~ uniformSubsetPMF t`,
`z ~ projPMF Tᶜ p`, and the uniform average over `j : ↥(Tᶜ : Finset ι)`. -/
theorem expectPMF_seqRestrictionPMF_succ {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (ht : t + 1 ≤ Fintype.card ι) (p : PMF (Hypergrid m))
    (i : Fin (t + 1)) (f : (T : Finset ι) → ↥(Tᶜ : Finset ι) →
      Hypergrid (fun k : (Tᶜ : Finset ι) ↦ m k.1) → ℝ) :
    expectPMF (seqRestrictionPMF (t + 1) ht p) (fun q ↦
      f (seqSet (punctureSeq q.1 i)) ⟨q.1 i, mem_compl_seqSet_punctureSeq q.1 i⟩
        (fun k ↦ q.2 k.1)) =
      expectPMF (uniformSubsetPMF t (Nat.le_of_succ_le ht)) (fun T ↦
        expectPMF (projPMF Tᶜ p) (fun z ↦
          ((Fintype.card ι - t : ℕ) : ℝ)⁻¹ * ∑ j : ↥(Tᶜ : Finset ι), f T j z)) := by
  rw [seqRestrictionPMF_def, expectPMF_bind]
  simp_rw [expectPMF_map]
  let h : CoordSeq t ι → ι → ℝ := fun τ j ↦
    if hj : j ∈ (seqSet τ)ᶜ then
      expectPMF p (fun y ↦ f (seqSet τ) ⟨j, hj⟩ (fun k ↦ y k.1))
    else 0
  have hmatch (π : CoordSeq (t + 1) ι) :
      expectPMF p (fun y ↦ f (seqSet (punctureSeq π i))
        ⟨π i, mem_compl_seqSet_punctureSeq π i⟩ (fun k ↦ y k.1)) =
        h (punctureSeq π i) (π i) := by
    dsimp only [h]
    split_ifs with hj
    · rfl
    · exact absurd (mem_compl_seqSet_punctureSeq π i) hj
  simp_rw [hmatch]
  rw [expectPMF_uniformSeqPMF_succ ht i h]
  have hseq (τ : CoordSeq t ι) :
      ((Fintype.card ι - t : ℕ) : ℝ)⁻¹ * ∑ j ∈ (seqSet τ)ᶜ, h τ j =
        expectPMF (projPMF (seqSet τ)ᶜ p) (fun z ↦
          ((Fintype.card ι - t : ℕ) : ℝ)⁻¹ *
            ∑ j : ↥((seqSet τ)ᶜ : Finset ι), f (seqSet τ) j z) := by
    rw [expectPMF_const_mul, expectPMF_sum]
    congr 1
    rw [← Finset.sum_coe_sort ((seqSet τ)ᶜ : Finset ι) (fun j ↦ h τ j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [h]
    split_ifs with hj
    · rw [projPMF_def, expectPMF_map]
    · exact absurd j.2 hj
  simp_rw [hseq]
  rw [← map_seqSet_uniformSeqPMF (Nat.le_of_succ_le ht), expectPMF_map]

private lemma toProbDist_seqRestrictionPMF {ι : Type*} [Fintype ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (ht : t ≤ Fintype.card ι) (p : PMF (Hypergrid m))
    (π : CoordSeq t ι) (y : Hypergrid m) :
    (seqRestrictionPMF t ht p).toProbDist (π, y) =
      (uniformSeqPMF t ht).toProbDist π * p.toProbDist y := by
  classical
  rw [PMF.toProbDist_apply, seqRestrictionPMF_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun π' _ ↦ ENNReal.mul_ne_top ((uniformSeqPMF t ht).apply_ne_top π')
      ((p.map fun y' ↦ (π', y')).apply_ne_top (π, y)))]
  rw [Finset.sum_eq_single π]
  · rw [ENNReal.toReal_mul, ← PMF.toProbDist_apply, ← PMF.toProbDist_apply, toProbDist_map,
      Finset.sum_eq_single y]
    · intro y' hy' hne; exfalso; rw [mem_filter] at hy'; exact hne (congrArg Prod.snd hy'.2)
    · intro hmem; exfalso; exact hmem (mem_filter.mpr ⟨mem_univ y, rfl⟩)
  · intro π' _ hne
    suffices (p.map fun y' ↦ (π', y')) (π, y) = 0 by simp [this]
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
    intro y' _; simp [show (π, y) ≠ (π', y') from fun h ↦ hne (congrArg Prod.fst h).symm]
  · intro hmem; exact absurd (mem_univ π) hmem

private lemma expectPMF_fixedSizeRestrictionPMF_eq_projPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] {t : ℕ} (ht : t ≤ Fintype.card ι) (p : PMF (Hypergrid m))
    (g : Restriction m → ℝ) :
    expectPMF (fixedSizeRestrictionPMF t ht p) g =
      expectPMF (uniformSubsetPMF t ht) (fun T ↦
        expectPMF (projPMF Tᶜ p) (fun z ↦ g (restrictionOfCompl T z))) := by
  rw [fixedSizeRestrictionPMF_def, expectPMF_bind]
  congr 1; ext T
  rw [expectPMF_map, expectPMF_projPMF_restrictionOfCompl]

/-- Case 1 of Lemma `\ref{Lemma3.1}` (`main.tex:1216-1265`): given Case 1 witnesses
`(d, ζ', ξ, E')` from `sec4_2_case_split`, the sum of expected conditioned bias norms at sizes
`t` and `t + 1` satisfies the lower bound with explicit constant `2^24`. -/
theorem lemma3_1_case1 {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (ht1 : 1 ≤ t) (htn : t < Fintype.card ι)
    (hm : ValidSideLengths m) (p : PMF (Hypergrid m))
    (hα : 0 < expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ tvDistUniform (projPMF Tᶜ p)))
    {d : ℕ} {ζ' ξ : ℝ} {E' : Finset (Finset ι)} (hd1 : 1 ≤ d) (hζ' : 0 < ζ') (hξ : 0 < ξ)
    (hE'_prob : ζ' ≤ probEvent (uniformSubsetPMF t htn.le) E')
    (hE'_deg : ∀ T ∈ E', ξ ≤ probEvent (projPMF Tᶜ p) (univ.filter fun x ↦
      d ≤ (unevenDigraph (maxSide m) (projPMF Tᶜ p)).outDegree x ∧
      (unevenDigraph (maxSide m) (projPMF Tᶜ p)).outDegree x ≤ 2 * d))
    (hbound :
      let n := Fintype.card ι
      let m_max := maxSide m
      let α := expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ tvDistUniform (projPMF Tᶜ p))
      let L_nmα := Real.log ((n : ℝ) * (m_max : ℝ) / α) + 1
      α / ((2 ^ 20 : ℝ) * (m_max : ℝ) * L_nmα ^ 5) ≤ ζ' * √(d : ℝ) * ξ) :
    let α := expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ tvDistUniform (projPMF Tᶜ p))
    α / ((2 ^ 24 : ℝ) * (maxSide m : ℝ) ^ 2 *
        (Real.log ((Fintype.card ι : ℝ) * (maxSide m : ℝ) / α) + 1) ^ 5) *
      ((t : ℝ) / (Fintype.card ι : ℝ)) ≤
      expectPMF (fixedSizeRestrictionPMF t htn.le p) (restrictedBiasNorm p) +
        expectPMF (fixedSizeRestrictionPMF (t + 1) htn p) (restrictedBiasNorm p) := by
  classical
  intro α
  let n := Fintype.card ι
  let m_max := maxSide m
  let L_nmα := Real.log ((n : ℝ) * (m_max : ℝ) / α) + 1
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < n)
  have hm2_nat : 2 ≤ m_max := (hm.two_le i₀).trans (le_maxSide m i₀)
  have hm2 : (2 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm2_nat
  have hm_pos : (0 : ℝ) < (m_max : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hα_pos : 0 < α := hα
  have hα_le1 : α ≤ 1 := expectPMF_le_of_le _ fun _ ↦ tvDistUniform_le_one _
  have hL_pos : 0 < L_nmα := by
    have hge1 : 1 ≤ (n : ℝ) * (m_max : ℝ) / α := by rw [le_div_iff₀ hα_pos]; nlinarith
    have := Real.log_nonneg hge1
    dsimp only [L_nmα]; linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsqrt_d_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have ht_le_n : (t : ℝ) / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast htn.le
  have hEt_nn : 0 ≤ expectPMF (fixedSizeRestrictionPMF t htn.le p) (restrictedBiasNorm p) :=
    expectPMF_nonneg _ fun _ ↦ by rw [restrictedBiasNorm_def]; exact biasNorm_nonneg _
  have hEtp1_nn : 0 ≤ expectPMF (fixedSizeRestrictionPMF (t + 1) htn p) (restrictedBiasNorm p) :=
    expectPMF_nonneg _ fun _ ↦ by rw [restrictedBiasNorm_def]; exact biasNorm_nonneg _
  let contribPred : Restriction m → Prop := fun ρ ↦
    (1 / (m_max : ℝ)) * √((d : ℝ) / 32) ≤ restrictedBiasNorm p ρ
  let q : ℝ := expectPMF (fixedSizeRestrictionPMF t htn.le p)
    (fun ρ ↦ if contribPred ρ then (1 : ℝ) else 0)
  have hbound_div : α / ((2 ^ 24 : ℝ) * (m_max : ℝ) ^ 2 * L_nmα ^ 5) ≤
      ζ' * √(d : ℝ) * ξ / (16 * (m_max : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right hbound (by positivity : (0 : ℝ) ≤ 16 * (m_max : ℝ))
    refine le_trans (le_of_eq ?_) hdiv
    rw [div_div]; congr 1; ring
  by_cases hcaseA : ζ' * ξ / 2 ≤ q
  · have hEt_lb : (1 / (m_max : ℝ)) * √((d : ℝ) / 32) * q ≤
        expectPMF (fixedSizeRestrictionPMF t htn.le p) (restrictedBiasNorm p) := by
      rw [← expectPMF_const_mul]
      refine expectPMF_mono _ fun ρ ↦ ?_
      split_ifs with hρ
      · rw [mul_one]; exact hρ
      · rw [mul_zero, restrictedBiasNorm_def]; exact biasNorm_nonneg _
    have hconst : ζ' * √(d : ℝ) * ξ / (16 * (m_max : ℝ)) ≤
        (1 / (m_max : ℝ)) * √((d : ℝ) / 32) * (ζ' * ξ / 2) := by
      have hsq32 : √32 ≤ 8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [Real.sqrt_div (by positivity) 32]
      have hden : 2 * √32 ≤ 16 := by linarith
      have hnum_nn : 0 ≤ ζ' * √(d : ℝ) * ξ := mul_nonneg (mul_nonneg hζ'.le hsqrt_d_pos.le) hξ.le
      calc ζ' * √(d : ℝ) * ξ / (16 * (m_max : ℝ))
          ≤ ζ' * √(d : ℝ) * ξ / ((2 * √32) * (m_max : ℝ)) :=
            div_le_div_of_nonneg_left hnum_nn (by positivity)
              (mul_le_mul_of_nonneg_right hden hm_pos.le)
        _ = (1 / (m_max : ℝ)) * (√(d : ℝ) / √32) * (ζ' * ξ / 2) := by ring
    have hprod_ge := hconst.trans (mul_le_mul_of_nonneg_left hcaseA (by positivity))
    have hmul_t : α / ((2 ^ 24 : ℝ) * (m_max : ℝ) ^ 2 * L_nmα ^ 5) * ((t : ℝ) / (n : ℝ)) ≤
        α / ((2 ^ 24 : ℝ) * (m_max : ℝ) ^ 2 * L_nmα ^ 5) :=
      mul_le_of_le_one_right (by positivity) ht_le_n
    exact hmul_t.trans ((hbound_div.trans (hprod_ge.trans hEt_lb)).trans
      (le_add_of_nonneg_right hEtp1_nn))
  · push Not at hcaseA
    let X (i : Fin (t + 1)) (s : CoordSeq (t + 1) ι × Hypergrid m) : ℝ :=
      let T := seqSet (punctureSeq s.1 i)
      let ℓ := projPMF Tᶜ p
      let z : Hypergrid (fun k : (Tᶜ : Finset ι) ↦ m k.1) := fun k ↦ s.2 k.1
      let i_bar : ↥(Tᶜ : Finset ι) := ⟨s.1 i, mem_compl_seqSet_punctureSeq s.1 i⟩
      if (∃ b : ZMod (m (s.1 i)), (unevenDigraph m_max ℓ).Adj z (coordUpdate z i_bar b)) ∧
          ¬ IsTContributingUneven p d (punctureSeq s.1 i) s.2 then 1 else 0
    have hX_sum_le_d (π : CoordSeq (t + 1) ι) (y : Hypergrid m) (hy : 0 < p.toProbDist y) :
        ∑ i : Fin (t + 1), X i (π, y) ≤ (d : ℝ) := by
      let S := univ.filter fun i : Fin (t + 1) ↦ X i (π, y) = 1
      have hsum_eq : ∑ i : Fin (t + 1), X i (π, y) = (S.card : ℝ) := by
        have hpt (i : Fin (t + 1)) : X i (π, y) = if i ∈ S then 1 else 0 := by
          by_cases hi : i ∈ S
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]; exact (mem_filter.mp hi).2
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
            have hX01 : X i (π, y) = 1 ∨ X i (π, y) = 0 := by
              dsimp only [X]; split_ifs <;> simp
            exact hX01.resolve_left fun h1 ↦ hi (mem_filter.mpr ⟨mem_univ i, h1⟩)
        simp_rw [hpt]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_eq]
      by_contra hgt; push Not at hgt
      have hcard_ge : d + 1 ≤ S.card := by exact_mod_cast (hgt : (d : ℝ) < (S.card : ℝ))
      have huneven : ∀ k ∈ S, ∃ b : ZMod (m (π k)),
          (unevenDigraph m_max (projPMF (seqSet (punctureSeq π k))ᶜ p)).Adj
            (fun j : ↥((seqSet (punctureSeq π k))ᶜ : Finset ι) ↦ y j.1)
            (coordUpdate (fun j : ↥((seqSet (punctureSeq π k))ᶜ : Finset ι) ↦ y j.1)
              ⟨π k, mem_compl_seqSet_punctureSeq π k⟩ b) := by
        intro k hk
        have hk' := (mem_filter.mp hk).2
        dsimp only [X] at hk'; split_ifs at hk' with hcond
        · exact hcond.1
        · norm_num at hk'
      obtain ⟨k, hkS, hk_contrib⟩ := lemma3_9 p π y hy S hcard_ge huneven
      have hk' := (mem_filter.mp hkS).2
      dsimp only [X] at hk'; split_ifs at hk' with hcond
      · exact hcond.2 hk_contrib
      · norm_num at hk'
    have hbias_lb (π : CoordSeq (t + 1) ι) (y : Hypergrid m) :
        ((1 / 3 : ℝ) ^ 2) * (∑ i : Fin (t + 1), X i (π, y)) ≤
          biasNormSq (condPMF p (seqRestriction π y)) := by
      have hm_ratio : (1 / 3 : ℝ) ≤ (m_max : ℝ) / (2 * ((m_max : ℝ) + 1)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      have hpick : ∀ i : Fin (t + 1), ∃ c : ZMod (m (π i)),
          (1 / 3 : ℝ) ^ 2 * X i (π, y) ≤
            (coordBias (condPMF p (seqRestriction π y)) ⟨π i, mem_stars_seqRestriction π y i⟩
              c (y (π i))) ^ 2 := by
        intro i
        by_cases hX1 : X i (π, y) = 1
        · have hcond : ∃ b : ZMod (m (π i)),
              (unevenDigraph m_max (projPMF (seqSet (punctureSeq π i))ᶜ p)).Adj
                (fun k ↦ y k.1) (coordUpdate (fun k ↦ y k.1)
                  ⟨π i, mem_compl_seqSet_punctureSeq π i⟩ b) := by
            dsimp only [X] at hX1; split_ifs at hX1 with hc
            · exact hc.1
            · norm_num at hX1
          obtain ⟨b, hb⟩ := hcond
          refine ⟨b, ?_⟩
          have h37 := lemma3_7 p π y i b
          have hif : (if (unevenDigraph m_max (projPMF (seqSet (punctureSeq π i))ᶜ p)).Adj
              (fun k ↦ y k.1) (coordUpdate (fun k ↦ y k.1)
                ⟨π i, mem_compl_seqSet_punctureSeq π i⟩ b)
              then (m_max : ℝ) / (2 * ((m_max : ℝ) + 1)) else 0) =
              (m_max : ℝ) / (2 * ((m_max : ℝ) + 1)) := ite_eq_left_iff.mpr fun h ↦ absurd hb h
          dsimp only at h37; rw [hif] at h37
          have hle : (m_max : ℝ) / (2 * ((m_max : ℝ) + 1)) ≤
              |coordBias (condPMF p (seqRestriction π y))
                ⟨π i, mem_stars_seqRestriction π y i⟩ b (y (π i))| :=
            (le_add_of_nonneg_right (tsum_nonneg fun κ ↦ by split_ifs <;> positivity)).trans h37
          have h13_le : (1 / 3 : ℝ) ≤ |coordBias (condPMF p (seqRestriction π y))
              ⟨π i, mem_stars_seqRestriction π y i⟩ b (y (π i))| := hm_ratio.trans hle
          rw [hX1, mul_one]
          exact (pow_le_pow_left₀ (by norm_num) h13_le 2).trans_eq (sq_abs _)
        · refine ⟨y (π i), ?_⟩
          have hX0 : X i (π, y) = 0 := by
            dsimp only [X] at hX1 ⊢; split_ifs at hX1 ⊢ <;> [exact absurd rfl hX1; rfl]
          rw [hX0, mul_zero]; exact sq_nonneg _
      choose c hc using hpick
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun i _ ↦ hc i).trans
        (sum_sq_coordBias_le_biasNormSq_seqRestriction p π y c)
    have hEtp1_lb : (1 / (3 * √(d : ℝ))) *
        ∑ i : Fin (t + 1), expectPMF (seqRestrictionPMF (t + 1) htn p) (X i) ≤
        expectPMF (fixedSizeRestrictionPMF (t + 1) htn p) (restrictedBiasNorm p) := by
      rw [← map_seqRestriction_eq_fixedSizeRestrictionPMF htn p, expectPMF_map,
        ← expectPMF_sum, ← expectPMF_const_mul, expectPMF_def, expectPMF_def]
      refine Finset.sum_le_sum fun ⟨π, y⟩ _ ↦ ?_
      rcases (p.toProbDist_nonneg y).eq_or_lt with hy0 | hy_pos
      · rw [toProbDist_seqRestrictionPMF, ← hy0, mul_zero, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_
          ((seqRestrictionPMF (t + 1) htn p).toProbDist_nonneg _)
        have hs_nn : 0 ≤ ∑ i : Fin (t + 1), X i (π, y) :=
          Finset.sum_nonneg fun i _ ↦ by dsimp only [X]; split_ifs <;> norm_num
        have hs_le := hX_sum_le_d π y hy_pos
        have hsq_le : ((∑ i : Fin (t + 1), X i (π, y)) / √(d : ℝ)) ^ 2 ≤
            ∑ i : Fin (t + 1), X i (π, y) := by
          rw [div_pow, Real.sq_sqrt hd_pos.le, div_le_iff₀ hd_pos, sq]
          exact mul_le_mul_of_nonneg_left hs_le hs_nn
        have hsqrt_s : (∑ i : Fin (t + 1), X i (π, y)) / √(d : ℝ) ≤
            √(∑ i : Fin (t + 1), X i (π, y)) :=
          (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq_le)
        have hrt_b : (1 / 3 : ℝ) * √(∑ i : Fin (t + 1), X i (π, y)) ≤
            restrictedBiasNorm p (seqRestriction π y) := by
          rw [restrictedBiasNorm_def, biasNorm_def]
          have hsq := Real.sqrt_le_sqrt (hbias_lb π y)
          rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at hsq
        calc (1 / (3 * √(d : ℝ))) * ∑ i : Fin (t + 1), X i (π, y)
            = (1 / 3 : ℝ) * ((∑ i : Fin (t + 1), X i (π, y)) / √(d : ℝ)) := by ring
          _ ≤ (1 / 3 : ℝ) * √(∑ i : Fin (t + 1), X i (π, y)) :=
              mul_le_mul_of_nonneg_left hsqrt_s (by norm_num)
          _ ≤ restrictedBiasNorm p (seqRestriction π y) := hrt_b
    have hXi_lb (i : Fin (t + 1)) :
        (ζ' * ξ - q) * ((d : ℝ) / ((n : ℝ) * (m_max : ℝ))) ≤
          expectPMF (seqRestrictionPMF (t + 1) htn p) (X i) := by
      let f : (T : Finset ι) → ↥(Tᶜ : Finset ι) →
          Hypergrid (fun k : (Tᶜ : Finset ι) ↦ m k.1) → ℝ := fun T j z ↦
        if T ∈ E' ∧ d ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree z ∧
            ¬ contribPred (restrictionOfCompl T z) ∧
            hasUnevenOutAlong m_max (projPMF Tᶜ p) z j then 1 else 0
      have hf_le (s : CoordSeq (t + 1) ι × Hypergrid m) :
          f (seqSet (punctureSeq s.1 i)) ⟨s.1 i, mem_compl_seqSet_punctureSeq s.1 i⟩
            (fun k ↦ s.2 k.1) ≤ X i s := by
        dsimp only [f, X]; split_ifs with hf hX
        · exact le_rfl
        · exfalso; apply hX
          refine ⟨hasUnevenOutAlong_iff.mp hf.2.2.2, ?_⟩
          rw [isTContributingUneven_iff, seqRestriction_eq_restrictionOfCompl]
          exact hf.2.2.1
        · exact zero_le_one
        · exact le_rfl
      have hsucc := expectPMF_seqRestrictionPMF_succ htn p i f
      have hpt_z (T : Finset ι) (z : Hypergrid (fun k : (Tᶜ : Finset ι) ↦ m k.1)) :
          ((d : ℝ) / ((n : ℝ) * (m_max : ℝ))) *
              ((if T ∈ E' ∧ d ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree z
                then (1 : ℝ) else 0) -
               (if contribPred (restrictionOfCompl T z) then (1 : ℝ) else 0)) ≤
            ((n - t : ℕ) : ℝ)⁻¹ * ∑ j : ↥(Tᶜ : Finset ι), f T j z := by
        by_cases hcond : T ∈ E' ∧ d ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree z ∧
            ¬ contribPred (restrictionOfCompl T z)
        · have hsub1 : ((if T ∈ E' ∧ d ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree z
              then (1 : ℝ) else 0) -
              (if contribPred (restrictionOfCompl T z) then (1 : ℝ) else 0)) = 1 := by
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcond.1, hcond.2.1⟩ h,
              ite_eq_right_iff.mpr fun h ↦ absurd h hcond.2.2, sub_zero]
          rw [hsub1, mul_one]
          let J := (univ : Finset ↥(Tᶜ : Finset ι)).filter fun j ↦
            hasUnevenOutAlong m_max (projPMF Tᶜ p) z j
          have hsum_J : ∑ j : ↥(Tᶜ : Finset ι), f T j z = (J.card : ℝ) := by
            have hpt_j (j : ↥(Tᶜ : Finset ι)) : f T j z = if j ∈ J then 1 else 0 := by
              by_cases hj : j ∈ J
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
                have hj' := (mem_filter.mp hj).2
                dsimp only [f]
                exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcond.1, hcond.2.1, hcond.2.2, hj'⟩ h
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
                dsimp only [f]
                exact ite_eq_right_iff.mpr fun hf ↦
                  False.elim (hj (mem_filter.mpr ⟨mem_univ j, hf.2.2.2⟩))
            simp_rw [hpt_j]
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hdeg_le : d ≤ J.card * m_max := by
            have hsum_out := sum_card_coordUpdate_eq_outDegree
              (unevenDigraph m_max (projPMF Tᶜ p)) z
              (fun _ hy ↦ (isUnevenEdge_iff.mp (unevenDigraph_adj_iff.mp hy).1).1)
            have hzero_off : ∀ j : ↥(Tᶜ : Finset ι), j ∉ J →
                #(univ.filter fun b : ZMod (m j.1) ↦
                  (unevenDigraph m_max (projPMF Tᶜ p)).Adj z (coordUpdate z j b)) = 0 := by
              intro j hj; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro b _ hadj
              exact hj (mem_filter.mpr ⟨mem_univ j, hasUnevenOutAlong_iff.mpr ⟨b, hadj⟩⟩)
            calc d ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree z := hcond.2.1
              _ = ∑ j : ↥(Tᶜ : Finset ι), #(univ.filter fun b : ZMod (m j.1) ↦
                    (unevenDigraph m_max (projPMF Tᶜ p)).Adj z (coordUpdate z j b)) :=
                  hsum_out.symm
              _ = ∑ j ∈ J, #(univ.filter fun b : ZMod (m j.1) ↦
                    (unevenDigraph m_max (projPMF Tᶜ p)).Adj z (coordUpdate z j b)) :=
                  (Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ hzero_off j hj).symm
              _ ≤ ∑ _j ∈ J, m_max := Finset.sum_le_sum fun j _ ↦
                  (Finset.card_le_univ _).trans (by rw [ZMod.card]; exact le_maxSide m j.1)
              _ = J.card * m_max := by simp
          have hJ_lb : (d : ℝ) / (m_max : ℝ) ≤ (J.card : ℝ) := by
            rw [div_le_iff₀ hm_pos]; exact_mod_cast hdeg_le
          have hinv_ge : (n : ℝ)⁻¹ ≤ ((n - t : ℕ) : ℝ)⁻¹ :=
            inv_anti₀ (by exact_mod_cast (by omega : 0 < n - t))
              (by exact_mod_cast Nat.sub_le n t)
          rw [hsum_J]
          calc (d : ℝ) / ((n : ℝ) * (m_max : ℝ))
              = (n : ℝ)⁻¹ * ((d : ℝ) / (m_max : ℝ)) := by ring
            _ ≤ ((n - t : ℕ) : ℝ)⁻¹ * (J.card : ℝ) :=
                mul_le_mul hinv_ge hJ_lb (by positivity) (by positivity)
        · have hsub_le0 : ((if T ∈ E' ∧ d ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree z
              then (1 : ℝ) else 0) -
              (if contribPred (restrictionOfCompl T z) then (1 : ℝ) else 0)) ≤ 0 := by
            split_ifs with h1 h2
            · linarith
            · exfalso; exact hcond ⟨h1.1, h1.2, h2⟩
            · linarith
            · linarith
          exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub_le0).trans
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by
              dsimp only [f]; split_ifs <;> norm_num))
      have hfirst : ζ' * ξ ≤ expectPMF (uniformSubsetPMF t htn.le) (fun T ↦
          expectPMF (projPMF Tᶜ p) (fun z ↦
            if T ∈ E' ∧ d ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree z
            then (1 : ℝ) else 0)) := by
        have hstep (T : Finset ι) :
            (if T ∈ E' then ξ else 0) ≤ expectPMF (projPMF Tᶜ p) (fun z ↦
              if T ∈ E' ∧ d ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree z
              then (1 : ℝ) else 0) := by
          by_cases hT : T ∈ E'
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hT h]
            have hsub_deg : (univ.filter fun z ↦
                d ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree z ∧
                (unevenDigraph m_max (projPMF Tᶜ p)).outDegree z ≤ 2 * d) ⊆
                (univ.filter fun z ↦
                  d ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree z) :=
              fun z hz ↦ mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).2.1⟩
            have hp_mono : probEvent (projPMF Tᶜ p) (univ.filter fun z ↦
                d ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree z ∧
                (unevenDigraph m_max (projPMF Tᶜ p)).outDegree z ≤ 2 * d) ≤
                probEvent (projPMF Tᶜ p) (univ.filter fun z ↦
                  d ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree z) := by
              rw [probEvent_def, probEvent_def]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub_deg fun z _ _ ↦
                (projPMF Tᶜ p).toProbDist_nonneg z
            have hprob_eq : probEvent (projPMF Tᶜ p) (univ.filter fun z ↦
                d ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree z) =
                expectPMF (projPMF Tᶜ p) (fun z ↦
                  if T ∈ E' ∧ d ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree z
                  then (1 : ℝ) else 0) := by
              rw [probEvent_eq_expectPMF, expectPMF_def, expectPMF_def]
              refine Finset.sum_congr rfl fun z _ ↦ ?_; simp [hT]
            exact (hE'_deg T hT).trans (hp_mono.trans_eq hprob_eq)
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hT]
            exact expectPMF_nonneg _ fun z ↦ by split_ifs <;> norm_num
        have hsum_E' : ζ' * ξ ≤ expectPMF (uniformSubsetPMF t htn.le)
            (fun T ↦ if T ∈ E' then ξ else 0) := by
          have heq : expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ if T ∈ E' then ξ else 0) =
              probEvent (uniformSubsetPMF t htn.le) E' * ξ := by
            rw [expectPMF_def, probEvent_def, Finset.sum_mul,
              ← Finset.sum_subset (Finset.subset_univ E') (fun T _ hT ↦ by simp [hT])]
            exact Finset.sum_congr rfl fun T hT ↦ by simp [hT]
          rw [heq]; exact mul_le_mul_of_nonneg_right hE'_prob hξ.le
        exact hsum_E'.trans (expectPMF_mono _ hstep)
      have hsecond : expectPMF (uniformSubsetPMF t htn.le) (fun T ↦
          expectPMF (projPMF Tᶜ p) (fun z ↦
            if contribPred (restrictionOfCompl T z) then (1 : ℝ) else 0)) = q :=
        (expectPMF_fixedSizeRestrictionPMF_eq_projPMF htn.le p
          (fun ρ ↦ if contribPred ρ then (1 : ℝ) else 0)).symm
      calc (ζ' * ξ - q) * ((d : ℝ) / ((n : ℝ) * (m_max : ℝ)))
          = ((d : ℝ) / ((n : ℝ) * (m_max : ℝ))) * (ζ' * ξ - q) := by ring
        _ ≤ ((d : ℝ) / ((n : ℝ) * (m_max : ℝ))) *
              (expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ expectPMF (projPMF Tᶜ p) (fun z ↦
                if T ∈ E' ∧ d ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree z
                then (1 : ℝ) else 0)) -
               expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ expectPMF (projPMF Tᶜ p) (fun z ↦
                if contribPred (restrictionOfCompl T z) then (1 : ℝ) else 0))) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ expectPMF (projPMF Tᶜ p) (fun z ↦
              ((d : ℝ) / ((n : ℝ) * (m_max : ℝ))) *
                ((if T ∈ E' ∧ d ≤ (unevenDigraph m_max (projPMF Tᶜ p)).outDegree z
                  then (1 : ℝ) else 0) -
                 (if contribPred (restrictionOfCompl T z) then (1 : ℝ) else 0)))) := by
              simp_rw [← expectPMF_sub, ← expectPMF_const_mul]
        _ ≤ expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ expectPMF (projPMF Tᶜ p) (fun z ↦
              ((n - t : ℕ) : ℝ)⁻¹ * ∑ j : ↥(Tᶜ : Finset ι), f T j z)) :=
              expectPMF_mono _ fun T ↦ expectPMF_mono _ fun z ↦ hpt_z T z
        _ = expectPMF (seqRestrictionPMF (t + 1) htn p) (fun s ↦
              f (seqSet (punctureSeq s.1 i)) ⟨s.1 i, mem_compl_seqSet_punctureSeq s.1 i⟩
                (fun k ↦ s.2 k.1)) := hsucc.symm
        _ ≤ expectPMF (seqRestrictionPMF (t + 1) htn p) (X i) := expectPMF_mono _ hf_le
    have hsum_Xi_lb : ((t : ℝ) + 1) * (ζ' * ξ / 2) * ((d : ℝ) / ((n : ℝ) * (m_max : ℝ))) ≤
        ∑ i : Fin (t + 1), expectPMF (seqRestrictionPMF (t + 1) htn p) (X i) := by
      calc ((t : ℝ) + 1) * (ζ' * ξ / 2) * ((d : ℝ) / ((n : ℝ) * (m_max : ℝ)))
          = ∑ _i : Fin (t + 1), (ζ' * ξ / 2) * ((d : ℝ) / ((n : ℝ) * (m_max : ℝ))) := by
            simp [Finset.sum_const]; ring
        _ ≤ ∑ i : Fin (t + 1), expectPMF (seqRestrictionPMF (t + 1) htn p) (X i) :=
            Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_right
              (by linarith : ζ' * ξ / 2 ≤ ζ' * ξ - q) (by positivity)).trans (hXi_lb i)
    have hcaseB : α / ((2 ^ 24 : ℝ) * (m_max : ℝ) ^ 2 * L_nmα ^ 5) * ((t : ℝ) / (n : ℝ)) ≤
        expectPMF (fixedSizeRestrictionPMF (t + 1) htn p) (restrictedBiasNorm p) := by
      have h6_le_16 : ζ' * √(d : ℝ) * ξ / (16 * (m_max : ℝ)) * ((t : ℝ) / (n : ℝ)) ≤
          (1 / (6 * (m_max : ℝ))) * (ζ' * √(d : ℝ) * ξ) * (((t : ℝ) + 1) / (n : ℝ)) := by
        have h1 : (1 / (16 * (m_max : ℝ))) ≤ 1 / (6 * (m_max : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        have h2 : (t : ℝ) / (n : ℝ) ≤ ((t : ℝ) + 1) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hn_pos.le
        have hnn : 0 ≤ ζ' * √(d : ℝ) * ξ := mul_nonneg (mul_nonneg hζ'.le hsqrt_d_pos.le) hξ.le
        calc ζ' * √(d : ℝ) * ξ / (16 * (m_max : ℝ)) * ((t : ℝ) / (n : ℝ))
            = (1 / (16 * (m_max : ℝ))) * (ζ' * √(d : ℝ) * ξ) * ((t : ℝ) / (n : ℝ)) := by ring
          _ ≤ (1 / (6 * (m_max : ℝ))) * (ζ' * √(d : ℝ) * ξ) * ((t : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hnn) (by positivity)
          _ ≤ (1 / (6 * (m_max : ℝ))) * (ζ' * √(d : ℝ) * ξ) * (((t : ℝ) + 1) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
      have hmul_eq : (1 / (6 * (m_max : ℝ))) * (ζ' * √(d : ℝ) * ξ) * (((t : ℝ) + 1) / (n : ℝ)) =
          (1 / (3 * √(d : ℝ))) *
            (((t : ℝ) + 1) * (ζ' * ξ / 2) * ((d : ℝ) / ((n : ℝ) * (m_max : ℝ)))) := by
        field_simp [hsqrt_d_pos.ne', hm_pos.ne', hn_pos.ne']
        rw [Real.sq_sqrt hd_pos.le]; ring
      have h1 := h6_le_16.trans_eq hmul_eq
      have h2 := h1.trans ((mul_le_mul_of_nonneg_left hsum_Xi_lb (by positivity)).trans hEtp1_lb)
      exact (mul_le_mul_of_nonneg_right hbound_div (by positivity)).trans h2
    exact hcaseB.trans (le_add_of_nonneg_left hEt_nn)

end PuncturedExpectationAndCase1

end Papers.arxiv_2302_09013
