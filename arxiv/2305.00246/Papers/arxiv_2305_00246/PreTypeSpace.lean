module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Dekking, Karoly Simon, Balazs
   Szekely, Nora Szekeres, "The interior of randomly perturbed self-similar sets on the line",
   arXiv:2305.00246, https://arxiv.org/abs/2305.00246, DOI:
   https://doi.org/10.1016/j.aim.2024.109724. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pre-Type Space $T(0)$ for Homogeneous RIFSs

Deterministic Section 8 geometry of the pre-type space $T(0)$ for a homogeneous random iterated
function system (RIFS) on $\mathbb{R}$ with contraction ratio $a \in (0, 1)$ and translation
support intervals $(t_i - \theta_i, t_i + \theta_i)$ ($i \in \mathrm{Fin}\, L$, $L > 0$,
$\theta_i > 0$), following Michel Dekking, Károly Simon, Balázs Székely, and Nóra Szekeres,
*The interior of randomly perturbed self-similar sets on the line* (`arXiv:2305.00246`).

## Main declarations

- **Stripe decomposition**: `Papers.arxiv_2305_00246.mergeOpenIntervals`,
  `Papers.arxiv_2305_00246.rifsStripes`, `Papers.arxiv_2305_00246.rifsStripeCount`,
  `Papers.arxiv_2305_00246.stripeLeft`, `Papers.arxiv_2305_00246.stripeRight`,
  `Papers.arxiv_2305_00246.thetaMin`, `Papers.arxiv_2305_00246.minStripeWidth`,
  `Papers.arxiv_2305_00246.ell1`, `Papers.arxiv_2305_00246.ell2`,
  `Papers.arxiv_2305_00246.tildeAlpha`, `Papers.arxiv_2305_00246.tildeBeta`.
- **Pre-type operator & stabilization**: `Papers.arxiv_2305_00246.rifsPsi`,
  `Papers.arxiv_2305_00246.preTypeIter`, `Papers.arxiv_2305_00246.preTypeIterIntervals`,
  `Papers.arxiv_2305_00246.redIntervals`, `Papers.arxiv_2305_00246.stabilizationTime`,
  `Papers.arxiv_2305_00246.preTypeSpace`,
  `Papers.arxiv_2305_00246.exists_preTypeIter_stabilizes`,
  `Papers.arxiv_2305_00246.rifsPsi_preTypeSpace`,
  `Papers.arxiv_2305_00246.Ioo_subset_preTypeSpace_of_mem`.

## Source correspondence

Formalizes Section 8 of `arXiv:2305.00246`: stripe decomposition & boundary lines; operator
$\Psi$, iterates $V_m$, stabilization $N_0$, and pre-type
space $T(0)$; green/red intervals, Lemma `\label{z74}`, Remark `\label{z48}`,
Claims `\label{z51}` and `\label{z15}`, and Fact `\label{y70}`.

Two minor boundary omissions in `arXiv:2305.00246` are formalized in their exact form:
1. In Fact `\label{z27}`(a), the outermost endpoints $\widetilde{\alpha}, \widetilde{\beta}$ of
   $V_0 = (\widetilde{\alpha}, \widetilde{\beta})$ do not lie in the red-interval endpoint sets;
   left endpoints of $\mathcal{G}_m$ lie in
   $\{\widetilde{\alpha}\} \cup \bigcup_{\ell=1}^m \mathcal{J}_\ell$ and right endpoints in
   $\{\widetilde{\beta}\} \cup \bigcup_{\ell=1}^m \mathcal{B}_\ell$.
2. In Fact `\label{z26}`, $(\alpha', \beta') \cap T(\varepsilon)$ equals
   $[\alpha' + \varepsilon, \beta' - \varepsilon] \cap T(\varepsilon)$ (closed) rather than
   $(\alpha' + \varepsilon, \beta' - \varepsilon) \cap T(\varepsilon)$ (open), as used in
   Proposition `\label{z29}`.
-/

namespace Papers.arxiv_2305_00246

open Set MeasureTheory

/-! ### Private list and disjoint-open-interval infrastructure -/

/-- Minimum element of a list of real numbers (with default `0` on `[]`). -/
@[expose] public def listMin : List ℝ → ℝ
  | [] => 0 | [x] => x | x :: y :: r => min x (listMin (y :: r))

public lemma listMin_le : ∀ {l : List ℝ} {x : ℝ}, x ∈ l → listMin l ≤ x
  | [], _, h => by simp at h
  | [_], _, h => by simp_all [listMin]
  | _ :: _ :: _, _, h => (List.mem_cons.mp h).elim (fun e ↦ e ▸ min_le_left _ _)
      fun h ↦ le_trans (min_le_right _ _) (listMin_le h)

public lemma listMin_mem : ∀ {l : List ℝ}, l ≠ [] → listMin l ∈ l
  | [], h => absurd rfl h | [_], _ => by simp [listMin]
  | a :: b :: r, _ => by
    change min a (listMin (b :: r)) ∈ a :: b :: r
    rcases le_total a (listMin (b :: r)) with h | h
    · rw [min_eq_left h]; exact List.mem_cons_self
    · rw [min_eq_right h]; exact List.mem_cons_of_mem a (listMin_mem (List.cons_ne_nil b r))

/-- Auxiliary sort of interval pairs by left endpoint. -/
public noncomputable def sortByFst (ls : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  @List.insertionSort (ℝ × ℝ) (fun x y ↦ x.1 ≤ y.1) (fun _ _ ↦ Classical.propDecidable _) ls

private lemma mem_sortByFst {x : ℝ × ℝ} {l : List (ℝ × ℝ)} : x ∈ sortByFst l ↔ x ∈ l :=
  @List.mem_insertionSort (ℝ × ℝ) (fun x y ↦ x.1 ≤ y.1) (fun _ _ ↦ Classical.propDecidable _) l x

private lemma pairwise_sortByFst (l : List (ℝ × ℝ)) :
    (sortByFst l).Pairwise (fun x y ↦ x.1 ≤ y.1) :=
  @List.pairwise_insertionSort (ℝ × ℝ) (fun x y ↦ x.1 ≤ y.1)
    (fun _ _ ↦ Classical.propDecidable _) ⟨fun x y ↦ le_total x.1 y.1⟩ ⟨fun _ _ _ ↦ le_trans⟩ l

/-- Auxiliary sweep-line merge of sorted open intervals. -/
public noncomputable def mergeSortedAux (c d : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [(c, d)]
  | (u, v) :: rest => @ite _ (u < d) (Classical.propDecidable _)
      (mergeSortedAux c (max d v) rest) ((c, d) :: mergeSortedAux u v rest)

/-- Predicate asserting a list of pairs `(u, v)` represents ordered pairwise disjoint nonempty
open intervals. -/
@[expose] public def IsDisjointOpenList (ls : List (ℝ × ℝ)) : Prop :=
  (∀ p ∈ ls, p.1 < p.2) ∧ ls.Pairwise (fun p q ↦ p.2 ≤ q.1)

/-- Union of open intervals `(p.1, p.2)` over a list `ls`. -/
@[expose] public def openUnion (ls : List (ℝ × ℝ)) : Set ℝ := ⋃ p ∈ ls, Ioo p.1 p.2

private lemma openUnion_cons (p : ℝ × ℝ) (ps : List (ℝ × ℝ)) :
    openUnion (p :: ps) = Ioo p.1 p.2 ∪ openUnion ps := by ext x; simp [openUnion]

private lemma mem_openUnion_iff_getElem {ls : List (ℝ × ℝ)} {x : ℝ} :
    x ∈ openUnion ls ↔ ∃ j : Fin ls.length, ls[j.val].1 < x ∧ x < ls[j.val].2 := by
  simp only [openUnion, mem_iUnion, mem_Ioo]
  refine ⟨fun ⟨_, hp, h1, h2⟩ ↦ ?_, fun ⟨j, h1, h2⟩ ↦ ⟨_, List.getElem_mem j.isLt, h1, h2⟩⟩
  rcases List.getElem_of_mem hp with ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, h1, h2⟩

private lemma Ioo_union_Ioo_of_le_lt {c d u v : ℝ} (hcu : c ≤ u) (hud : u < d) :
    Ioo c d ∪ Ioo u v = Ioo c (max d v) := by
  ext x; simp only [mem_union, mem_Ioo, lt_max_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inl h2⟩)
      fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_lt hcu h1, Or.inr h2⟩,
    fun ⟨h1, h2⟩ ↦ h2.elim (fun h2 ↦ Or.inl ⟨h1, h2⟩) fun h2 ↦
      if hxd : x < d then Or.inl ⟨h1, hxd⟩ else Or.inr ⟨lt_of_lt_of_le hud (not_lt.mp hxd), h2⟩⟩

private lemma mergeSortedAux_ne_nil (c d : ℝ) : ∀ rest, mergeSortedAux c d rest ≠ []
  | [] => List.cons_ne_nil _ _
  | (_, _) :: rest => by simp only [mergeSortedAux]; split_ifs <;> simp [mergeSortedAux_ne_nil]

private lemma mergeSortedAux_props {c d : ℝ} (hcd : c < d) :
    ∀ {rest : List (ℝ × ℝ)},
      (∀ p ∈ rest, c ≤ p.1 ∧ p.1 < p.2) → rest.Pairwise (fun p q ↦ p.1 ≤ q.1) →
      IsDisjointOpenList (mergeSortedAux c d rest) ∧
      openUnion (mergeSortedAux c d rest) = Ioo c d ∪ openUnion rest ∧
      ∀ q ∈ mergeSortedAux c d rest, c ≤ q.1
  | [], _, _ => ⟨⟨by simp [mergeSortedAux, hcd], by simp [mergeSortedAux]⟩,
      by simp [mergeSortedAux, openUnion], by simp [mergeSortedAux]⟩
  | (u, v) :: tail, hrest, hpw => by
    have huv := hrest (u, v) List.mem_cons_self; rw [List.pairwise_cons] at hpw
    have htc : ∀ p ∈ tail, c ≤ p.1 ∧ p.1 < p.2 := fun p hp ↦ hrest p (List.mem_cons_of_mem _ hp)
    simp only [mergeSortedAux]; split_ifs with hud
    · obtain ⟨hd, hu, hge⟩ := mergeSortedAux_props (lt_of_lt_of_le hcd (le_max_left d v)) htc hpw.2
      exact ⟨hd, by rw [hu, openUnion_cons, ← union_assoc, Ioo_union_Ioo_of_le_lt huv.1 hud], hge⟩
    · obtain ⟨hd, hu, hge⟩ :=
        mergeSortedAux_props huv.2 (fun p hp ↦ ⟨hpw.1 p hp, (htc p hp).2⟩) hpw.2
      exact ⟨⟨fun p hp ↦ (List.mem_cons.mp hp).elim (fun e ↦ e ▸ hcd) (hd.1 p),
        List.pairwise_cons.mpr ⟨fun q hq ↦ le_trans (not_lt.mp hud) (hge q hq), hd.2⟩⟩,
        by rw [openUnion_cons, openUnion_cons, hu],
        fun q hq ↦ (List.mem_cons.mp hq).elim (fun e ↦ e ▸ le_rfl)
          fun hq ↦ le_trans huv.1 (hge q hq)⟩

private lemma mergeSortedAux_min_len {δ c d : ℝ} (hcd : δ ≤ d - c) :
    ∀ {rest : List (ℝ × ℝ)}, (∀ p ∈ rest, δ ≤ p.2 - p.1) →
      ∀ p ∈ mergeSortedAux c d rest, δ ≤ p.2 - p.1
  | [], _, _, hp => by simp only [mergeSortedAux, List.mem_singleton] at hp; subst hp; exact hcd
  | (u, v) :: tail, hrest, p, hp => by
    simp only [mergeSortedAux] at hp
    have ht : ∀ q ∈ tail, δ ≤ q.2 - q.1 := fun q hq ↦ hrest q (List.mem_cons_of_mem _ hq)
    split_ifs at hp
    · exact mergeSortedAux_min_len (le_trans hcd (by linarith [le_max_left d v])) ht p hp
    · exact (List.mem_cons.mp hp).elim (fun e ↦ e ▸ hcd)
        (mergeSortedAux_min_len (hrest (u, v) List.mem_cons_self) ht p)

private lemma getElem_fst_mono {ls : List (ℝ × ℝ)} (h : IsDisjointOpenList ls)
    {i j : ℕ} (hi : i < ls.length) (hj : j < ls.length) (hij : i ≤ j) : ls[i].1 ≤ ls[j].1 :=
  (eq_or_lt_of_le hij).elim (fun e ↦ by subst e; exact le_rfl) fun hlt ↦
    le_trans (le_of_lt (h.1 _ (List.getElem_mem hi)))
      ((List.pairwise_iff_getElem.mp h.2) i j hi hj hlt)

private lemma getElem_snd_mono {ls : List (ℝ × ℝ)} (h : IsDisjointOpenList ls)
    {i j : ℕ} (hi : i < ls.length) (hj : j < ls.length) (hij : i ≤ j) : ls[i].2 ≤ ls[j].2 :=
  (eq_or_lt_of_le hij).elim (fun e ↦ by subst e; exact le_rfl) fun hlt ↦
    le_trans ((List.pairwise_iff_getElem.mp h.2) i j hi hj hlt)
      (le_of_lt (h.1 _ (List.getElem_mem hj)))

public lemma getElem_eq_of_overlap {ls : List (ℝ × ℝ)} (h : IsDisjointOpenList ls)
    {i j : ℕ} (hi : i < ls.length) (hj : j < ls.length)
    (h1 : ls[i].1 < ls[j].2) (h2 : ls[j].1 < ls[i].2) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exfalso; linarith [(List.pairwise_iff_getElem.mp h.2) i j hi hj hij]
  · rfl
  · exfalso; linarith [(List.pairwise_iff_getElem.mp h.2) j i hj hi hji]

private lemma endpoint_not_mem_openUnion {ls : List (ℝ × ℝ)} (h : IsDisjointOpenList ls)
    {p : ℝ × ℝ} (hp : p ∈ ls) : p.1 ∉ openUnion ls ∧ p.2 ∉ openUnion ls := by
  rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩; have hlt := h.1 _ (List.getElem_mem hi)
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩ <;>
  · obtain ⟨j, h1, h2⟩ := mem_openUnion_iff_getElem.mp hm
    have heq := getElem_eq_of_overlap h hi j.isLt (by linarith) (by linarith)
    subst heq; linarith

public lemma Ioo_subset_component_of_subset_openUnion {ls : List (ℝ × ℝ)}
    (h : IsDisjointOpenList ls) {u v : ℝ} (huv : u < v) (hsub : Ioo u v ⊆ openUnion ls) :
    ∃ p ∈ ls, p.1 ≤ u ∧ v ≤ p.2 := by
  obtain ⟨j, h1, h2⟩ := mem_openUnion_iff_getElem.mp
    (hsub (show (u + v) / 2 ∈ Ioo u v from ⟨by linarith, by linarith⟩))
  have hp := List.getElem_mem j.isLt
  refine ⟨ls[j.val], hp, ?_, ?_⟩
  · by_contra hlt; push Not at hlt
    exact (endpoint_not_mem_openUnion h hp).1 (hsub ⟨hlt, by linarith⟩)
  · by_contra hlt; push Not at hlt
    exact (endpoint_not_mem_openUnion h hp).2 (hsub ⟨by linarith, hlt⟩)

public lemma Ioo_subset_Ioo_endpoints {u v a b : ℝ} (huv : u < v) (h : Ioo u v ⊆ Ioo a b) :
    a ≤ u ∧ v ≤ b := by
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt; have hm : u < min v a := lt_min huv hlt
    linarith [(h (show (u + min v a) / 2 ∈ Ioo u v from
      ⟨by linarith, by linarith [min_le_left v a]⟩)).1, min_le_right v a]
  · by_contra hlt; push Not at hlt; have hm : max u b < v := max_lt huv hlt
    linarith [(h (show (max u b + v) / 2 ∈ Ioo u v from
      ⟨by linarith [le_max_left u b], by linarith⟩)).2, le_max_right u b]

private lemma closure_openUnion {ls : List (ℝ × ℝ)} (hlt : ∀ p ∈ ls, p.1 < p.2) :
    closure (openUnion ls) = ⋃ p ∈ ls, Icc p.1 p.2 := by
  induction ls with
  | nil => simp [openUnion]
  | cons p ps ih =>
    rw [openUnion_cons, closure_union, closure_Ioo (ne_of_lt (hlt p List.mem_cons_self)),
      ih fun q hq ↦ hlt q (List.mem_cons_of_mem _ hq)]
    ext x; simp

public lemma frontier_openUnion {ls : List (ℝ × ℝ)} (h : IsDisjointOpenList ls) :
    frontier (openUnion ls) = ⋃ p ∈ ls, ({p.1, p.2} : Set ℝ) := by
  have ho : IsOpen (openUnion ls) := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_Ioo
  rw [frontier, ho.interior_eq, closure_openUnion h.1]
  ext x; simp only [mem_sdiff, mem_iUnion, mem_Icc, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨p, hp, h1, h2⟩, hnot⟩; refine ⟨p, hp, ?_⟩
    by_contra hne; push Not at hne
    exact hnot (mem_iUnion₂.mpr ⟨p, hp, lt_of_le_of_ne h1 (Ne.symm hne.1), lt_of_le_of_ne h2 hne.2⟩)
  · rintro ⟨p, hp, rfl | rfl⟩
    · exact ⟨⟨p, hp, le_rfl, le_of_lt (h.1 p hp)⟩, (endpoint_not_mem_openUnion h hp).1⟩
    · exact ⟨⟨p, hp, le_of_lt (h.1 p hp), le_rfl⟩, (endpoint_not_mem_openUnion h hp).2⟩

/-- Auxiliary extractor of complementary closed red intervals between adjacent green components. -/
public noncomputable def redIntervalsAux (V : Set ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [] | [_] => []
  | p :: q :: rest => @ite _ (p.2 ∈ V) (Classical.propDecidable _)
      ((p.2, q.1) :: redIntervalsAux V (q :: rest)) (redIntervalsAux V (q :: rest))

private lemma mem_redIntervalsAux_iff {V : Set ℝ} {r : ℝ × ℝ} :
    ∀ {ls : List (ℝ × ℝ)}, r ∈ redIntervalsAux V ls ↔
      ∃ k : ℕ, ∃ hk : k + 1 < ls.length, ls[k].2 ∈ V ∧ r = (ls[k].2, ls[k + 1].1)
  | [] => by simp [redIntervalsAux] | [_] => by simp [redIntervalsAux]
  | _ :: _ :: _ => by
    simp only [redIntervalsAux]; split_ifs with hp
    · simp only [List.mem_cons, mem_redIntervalsAux_iff]
      refine ⟨fun h ↦ h.elim (fun e ↦ ⟨0, by simp, hp, e⟩) fun ⟨k, hk, hm, hr⟩ ↦
        ⟨k + 1, Nat.succ_lt_succ hk, hm, hr⟩, fun ⟨k, hk, hm, hr⟩ ↦ ?_⟩
      cases k with
      | zero => exact Or.inl hr | succ k' => exact Or.inr ⟨k', Nat.lt_of_succ_lt_succ hk, hm, hr⟩
    · rw [mem_redIntervalsAux_iff]
      refine ⟨fun ⟨k, hk, hm, hr⟩ ↦ ⟨k + 1, Nat.succ_lt_succ hk, hm, hr⟩, fun ⟨k, hk, hm, hr⟩ ↦ ?_⟩
      cases k with
      | zero => exact absurd hm hp | succ k' => exact ⟨k', Nat.lt_of_succ_lt_succ hk, hm, hr⟩

private lemma pairwise_redIntervalsAux {V : Set ℝ} :
    ∀ {ls : List (ℝ × ℝ)}, IsDisjointOpenList ls →
      (redIntervalsAux V ls).Pairwise (fun r₁ r₂ ↦ r₁.2 < r₂.1)
  | [], _ => List.Pairwise.nil | [_], _ => List.Pairwise.nil
  | _ :: q :: rest, h => by
    have ht : IsDisjointOpenList (q :: rest) :=
      ⟨fun x hx ↦ h.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp h.2).2⟩
    simp only [redIntervalsAux]; split_ifs
    · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, pairwise_redIntervalsAux ht⟩
      rcases mem_redIntervalsAux_iff.mp hr with ⟨k, hk, _, rfl⟩
      exact lt_of_lt_of_le (h.1 q (List.mem_cons_of_mem _ List.mem_cons_self))
        (getElem_snd_mono ht (Nat.zero_lt_succ _) (Nat.lt_of_succ_lt hk) (Nat.zero_le k))
    · exact pairwise_redIntervalsAux ht

private lemma gap_not_mem_openUnion {L₂ : List (ℝ × ℝ)} (h2 : IsDisjointOpenList L₂)
    {k : ℕ} (hk : k + 1 < L₂.length) {x : ℝ} (hx1 : L₂[k].2 ≤ x) (hx2 : x ≤ L₂[k + 1].1) :
    x ∉ openUnion L₂ := fun hxm ↦ by
  obtain ⟨j, hj1, hj2⟩ := mem_openUnion_iff_getElem.mp hxm
  rcases Nat.lt_or_ge j.val (k + 1) with hjk | hkj
  · linarith [getElem_snd_mono h2 j.isLt (Nat.lt_of_succ_lt hk) (Nat.lt_succ_iff.mp hjk)]
  · linarith [getElem_fst_mono h2 hk j.isLt hkj]

private lemma nested_openUnion_red {L₁ L₂ : List (ℝ × ℝ)} (h2 : IsDisjointOpenList L₂)
    (hend : ∀ p ∈ L₁, ∃ δ > 0, Ioo p.1 (p.1 + δ) ⊆ openUnion L₂ ∧
      Ioo (p.2 - δ) p.2 ⊆ openUnion L₂) :
    (openUnion L₁ \ openUnion L₂ = ⋃ r ∈ redIntervalsAux (openUnion L₁) L₂, Icc r.1 r.2) ∧
    (∀ r ∈ redIntervalsAux (openUnion L₁) L₂,
      r.1 ≤ r.2 ∧ (∃ c ∈ L₁, c.1 < r.1 ∧ r.2 < c.2) ∧
      (∃ q₁ ∈ L₂, q₁.2 = r.1) ∧ (∃ q₂ ∈ L₂, q₂.1 = r.2)) := by
  have hred_prop : ∀ r ∈ redIntervalsAux (openUnion L₁) L₂,
      r.1 ≤ r.2 ∧ (∃ c ∈ L₁, c.1 < r.1 ∧ r.2 < c.2) ∧
      (∃ q₁ ∈ L₂, q₁.2 = r.1) ∧ (∃ q₂ ∈ L₂, q₂.1 = r.2) ∧
      Icc r.1 r.2 ⊆ openUnion L₁ \ openUnion L₂ := by
    intro r hr; rcases mem_redIntervalsAux_iff.mp hr with ⟨k, hk, hp2, rfl⟩
    have hk0 : k < L₂.length := Nat.lt_of_succ_lt hk
    obtain ⟨ic, hc1, hc2⟩ := mem_openUnion_iff_getElem.mp hp2; have hc := List.getElem_mem ic.isLt
    have hq_in_c : L₂[k + 1].1 < L₁[ic.val].2 := by
      by_contra hge; push Not at hge; obtain ⟨δ, hδ, _, hright⟩ := hend _ hc
      have hm : max L₂[k].2 (L₁[ic.val].2 - δ) < L₁[ic.val].2 := max_lt hc2 (sub_lt_self _ hδ)
      have hz := hright (show (max L₂[k].2 (L₁[ic.val].2 - δ) + L₁[ic.val].2) / 2 ∈ _ from
        ⟨by linarith [le_max_right L₂[k].2 (L₁[ic.val].2 - δ)], by linarith⟩)
      have hml := le_max_left L₂[k].2 (L₁[ic.val].2 - δ)
      exact gap_not_mem_openUnion h2 hk (by linarith) (by linarith) hz
    exact ⟨(List.pairwise_iff_getElem.mp h2.2) k (k + 1) hk0 hk (Nat.lt_succ_self k),
      ⟨_, hc, hc1, hq_in_c⟩, ⟨_, List.getElem_mem hk0, rfl⟩, ⟨_, List.getElem_mem hk, rfl⟩,
      fun x ⟨hx1, hx2⟩ ↦ ⟨mem_iUnion₂.mpr
        ⟨_, hc, lt_of_lt_of_le hc1 hx1, lt_of_le_of_lt hx2 hq_in_c⟩,
        gap_not_mem_openUnion h2 hk hx1 hx2⟩⟩
  refine ⟨Subset.antisymm ?_ (iUnion₂_subset fun r hr ↦ (hred_prop r hr).2.2.2.2),
    fun r hr ↦ let t := hred_prop r hr; ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1⟩⟩
  intro x ⟨hx1, hx2⟩
  obtain ⟨ic, hc1, hc2⟩ := mem_openUnion_iff_getElem.mp hx1; have hc := List.getElem_mem ic.isLt
  obtain ⟨δ, hδ, hleft, hright⟩ := hend _ hc
  have hmin : L₁[ic.val].1 < min x (L₁[ic.val].1 + δ) := lt_min hc1 (lt_add_of_pos_right _ hδ)
  obtain ⟨j₀, hj₀1, hj₀2⟩ := mem_openUnion_iff_getElem.mp (hleft
    (show (L₁[ic.val].1 + min x (L₁[ic.val].1 + δ)) / 2 ∈ _ from
      ⟨by linarith, by linarith [min_le_right x (L₁[ic.val].1 + δ)]⟩))
  have hzx : (L₁[ic.val].1 + min x (L₁[ic.val].1 + δ)) / 2 < x := by
    linarith [min_le_left x (L₁[ic.val].1 + δ)]
  have hj₀_le : L₂[j₀.val].2 ≤ x := by
    by_contra hlt; push Not at hlt
    exact hx2 (mem_iUnion₂.mpr ⟨_, List.getElem_mem j₀.isLt, lt_trans hj₀1 hzx, hlt⟩)
  have hmax : max x (L₁[ic.val].2 - δ) < L₁[ic.val].2 := max_lt hc2 (sub_lt_self _ hδ)
  obtain ⟨j₁, _, hj₁2⟩ := mem_openUnion_iff_getElem.mp (hright
    (show (max x (L₁[ic.val].2 - δ) + L₁[ic.val].2) / 2 ∈ _ from
      ⟨by linarith [le_max_right x (L₁[ic.val].2 - δ)], by linarith⟩))
  classical
  let S : Finset (Fin L₂.length) := Finset.univ.filter fun j ↦ L₂[j.val].2 ≤ x
  have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_le⟩
  let k := S.max' ⟨j₀, hj₀S⟩
  have hk_le : L₂[k.val].2 ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S ⟨j₀, hj₀S⟩)).2
  have hk_gt : L₁[ic.val].1 < L₂[k.val].2 :=
    lt_of_lt_of_le (by linarith) (getElem_snd_mono h2 j₀.isLt k.isLt (Finset.le_max' S j₀ hj₀S))
  have hk1 : k.val + 1 < L₂.length := Nat.lt_of_le_of_lt (by
    by_contra hge; push Not at hge
    linarith [getElem_snd_mono h2 j₁.isLt k.isLt (Nat.lt_succ_iff.mp hge),
      le_max_left x (L₁[ic.val].2 - δ)]) j₁.isLt
  have hx_lt_next : x < L₂[k.val + 1].2 := by
    by_contra hle; push Not at hle
    exact Nat.not_succ_le_self k.val
      (Finset.le_max' S ⟨k.val + 1, hk1⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
  have hx_le_next1 : x ≤ L₂[k.val + 1].1 := by
    by_contra hlt; push Not at hlt
    exact hx2 (mem_iUnion₂.mpr ⟨_, List.getElem_mem hk1, hlt, hx_lt_next⟩)
  exact mem_iUnion₂.mpr ⟨(L₂[k.val].2, L₂[k.val + 1].1),
    mem_redIntervalsAux_iff.mpr ⟨k.val, hk1,
      mem_iUnion₂.mpr ⟨_, hc, hk_gt, lt_of_le_of_lt hk_le hc2⟩, rfl⟩, hk_le, hx_le_next1⟩

private lemma nested_openUnion_endpoints {L₁ L₂ : List (ℝ × ℝ)}
    (h1 : IsDisjointOpenList L₁) (h2 : IsDisjointOpenList L₂) (hsub : openUnion L₂ ⊆ openUnion L₁)
    (hend : ∀ p ∈ L₁, ∃ δ > 0, Ioo p.1 (p.1 + δ) ⊆ openUnion L₂ ∧
      Ioo (p.2 - δ) p.2 ⊆ openUnion L₂) :
    (∀ p ∈ L₁, (∃ q ∈ L₂, q.1 = p.1) ∧ (∃ q ∈ L₂, q.2 = p.2)) ∧
    (∀ q ∈ L₂,
      ((∃ c ∈ L₁, c.1 = q.1) ∨ (∃ r ∈ redIntervalsAux (openUnion L₁) L₂, r.2 = q.1)) ∧
      ((∃ c ∈ L₁, c.2 = q.2) ∨ (∃ r ∈ redIntervalsAux (openUnion L₁) L₂, r.1 = q.2))) := by
  constructor
  · intro c hc; obtain ⟨δ, hδ, hleft, hright⟩ := hend c hc
    classical
    refine ⟨?_, ?_⟩
    · have hmem1 : ∀ {z : ℝ}, c.1 < z → z < c.1 + δ → ∃ j : Fin L₂.length,
          L₂[j.val].1 < z ∧ z < L₂[j.val].2 ∧ c.1 ≤ L₂[j.val].1 := fun hz1 hz2 ↦ by
        obtain ⟨j, hj1, hj2⟩ := mem_openUnion_iff_getElem.mp (hleft ⟨hz1, hz2⟩)
        refine ⟨j, hj1, hj2, ?_⟩; by_contra hlt; push Not at hlt
        exact (endpoint_not_mem_openUnion h1 hc).1
          (hsub (mem_iUnion₂.mpr ⟨_, List.getElem_mem j.isLt, hlt, by linarith⟩))
      let S : Finset (Fin L₂.length) := Finset.univ.filter fun j ↦ c.1 ≤ L₂[j.val].1
      obtain ⟨j_init, _, _, hj_ge⟩ := hmem1 (z := c.1 + δ / 2) (by linarith) (by linarith)
      have hSne : S.Nonempty := ⟨j_init, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ge⟩⟩
      let j₀ := S.min' hSne
      have hj₀ : c.1 ≤ L₂[j₀.val].1 := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      refine ⟨L₂[j₀.val], List.getElem_mem j₀.isLt, le_antisymm ?_ hj₀⟩
      by_contra hlt; push Not at hlt
      have hm : c.1 < min L₂[j₀.val].1 (c.1 + δ) := lt_min hlt (lt_add_of_pos_right c.1 hδ)
      obtain ⟨j, hj1, _, hjge⟩ := hmem1 (z := (c.1 + min L₂[j₀.val].1 (c.1 + δ)) / 2)
        (by linarith) (by linarith [min_le_right L₂[j₀.val].1 (c.1 + δ)])
      linarith [getElem_fst_mono h2 j₀.isLt j.isLt
        (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjge⟩)),
        min_le_left L₂[j₀.val].1 (c.1 + δ)]
    · have hmem2 : ∀ {z : ℝ}, c.2 - δ < z → z < c.2 → ∃ j : Fin L₂.length,
          L₂[j.val].1 < z ∧ z < L₂[j.val].2 ∧ L₂[j.val].2 ≤ c.2 := fun hz1 hz2 ↦ by
        obtain ⟨j, hj1, hj2⟩ := mem_openUnion_iff_getElem.mp (hright ⟨hz1, hz2⟩)
        refine ⟨j, hj1, hj2, ?_⟩; by_contra hlt; push Not at hlt
        exact (endpoint_not_mem_openUnion h1 hc).2
          (hsub (mem_iUnion₂.mpr ⟨_, List.getElem_mem j.isLt, by linarith, hlt⟩))
      let S : Finset (Fin L₂.length) := Finset.univ.filter fun j ↦ L₂[j.val].2 ≤ c.2
      obtain ⟨j_init, _, _, hj_le⟩ := hmem2 (z := c.2 - δ / 2) (by linarith) (by linarith)
      have hSne : S.Nonempty := ⟨j_init, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_le⟩⟩
      let j₀ := S.max' hSne
      have hj₀ : L₂[j₀.val].2 ≤ c.2 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      refine ⟨L₂[j₀.val], List.getElem_mem j₀.isLt, le_antisymm hj₀ ?_⟩
      by_contra hlt; push Not at hlt
      have hm : max L₂[j₀.val].2 (c.2 - δ) < c.2 := max_lt hlt (sub_lt_self c.2 hδ)
      obtain ⟨j, _, hj2, hjle⟩ := hmem2 (z := (max L₂[j₀.val].2 (c.2 - δ) + c.2) / 2)
        (by linarith [le_max_right L₂[j₀.val].2 (c.2 - δ)]) (by linarith)
      linarith [getElem_snd_mono h2 j.isLt j₀.isLt
        (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjle⟩)),
        le_max_left L₂[j₀.val].2 (c.2 - δ)]
  · intro q hq; rcases List.getElem_of_mem hq with ⟨k, hk, rfl⟩
    have hqlt := h2.1 _ (List.getElem_mem hk)
    obtain ⟨c, hc, hc1, hc2⟩ := Ioo_subset_component_of_subset_openUnion h1 hqlt
      (Subset.trans (fun _ hz ↦ mem_iUnion₂.mpr ⟨_, List.getElem_mem hk, hz⟩) hsub)
    obtain ⟨δ, hδ, hleft, hright⟩ := hend c hc
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hc1 with h | hlt
      · exact Or.inl ⟨c, hc, h⟩
      · have hmin : c.1 < min L₂[k].1 (c.1 + δ) := lt_min hlt (lt_add_of_pos_right c.1 hδ)
        obtain ⟨j, _, hj2⟩ := mem_openUnion_iff_getElem.mp (hleft
          (show (c.1 + min L₂[k].1 (c.1 + δ)) / 2 ∈ _ from
            ⟨by linarith, by linarith [min_le_right L₂[k].1 (c.1 + δ)]⟩))
        have hjk : j.val < k := by
          by_contra hge; push Not at hge
          linarith [getElem_fst_mono h2 hk j.isLt hge, min_le_left L₂[k].1 (c.1 + δ)]
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hmem : L₂[k'].2 ∈ openUnion L₁ := mem_iUnion₂.mpr ⟨c, hc,
          lt_of_lt_of_le (by linarith) (getElem_snd_mono h2 j.isLt (Nat.lt_of_succ_lt hk)
            (Nat.lt_succ_iff.mp hjk)),
          lt_of_le_of_lt ((List.pairwise_iff_getElem.mp h2.2) k' (k' + 1)
            (Nat.lt_of_succ_lt hk) hk (Nat.lt_succ_self k')) (lt_of_lt_of_le hqlt hc2)⟩
        exact Or.inr ⟨_, mem_redIntervalsAux_iff.mpr ⟨k', hk, hmem, rfl⟩, rfl⟩
    · rcases eq_or_lt_of_le hc2 with h | hlt
      · exact Or.inl ⟨c, hc, h.symm⟩
      · have hmax : max L₂[k].2 (c.2 - δ) < c.2 := max_lt hlt (sub_lt_self c.2 hδ)
        obtain ⟨j, _, hj2⟩ := mem_openUnion_iff_getElem.mp (hright
          (show (max L₂[k].2 (c.2 - δ) + c.2) / 2 ∈ _ from
            ⟨by linarith [le_max_right L₂[k].2 (c.2 - δ)], by linarith⟩))
        have hkj : k + 1 < L₂.length := Nat.lt_of_le_of_lt (by
          by_contra hge; push Not at hge
          linarith [getElem_snd_mono h2 j.isLt hk (Nat.lt_succ_iff.mp hge),
            le_max_left L₂[k].2 (c.2 - δ)]) j.isLt
        exact Or.inr ⟨_, mem_redIntervalsAux_iff.mpr ⟨k, hkj,
          mem_iUnion₂.mpr ⟨c, hc, lt_of_le_of_lt hc1 hqlt, hlt⟩, rfl⟩, rfl⟩

/-! ### Part 1: Canonical open-interval merging & stripe decomposition -/

public section

/-- Canonical merge of a finite list of open intervals `(u, v)` into a sorted list of
pairwise disjoint nonempty open intervals with the same union. -/
noncomputable def mergeOpenIntervals (ls : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  match sortByFst (ls.filter fun p ↦ @decide (p.1 < p.2) (Classical.propDecidable _)) with
  | [] => [] | (c, d) :: rest => mergeSortedAux c d rest

private lemma mergeOpenIntervals_core (ls : List (ℝ × ℝ)) :
    IsDisjointOpenList (mergeOpenIntervals ls) ∧
    openUnion (mergeOpenIntervals ls) = openUnion ls := by
  set filt := ls.filter (fun p : ℝ × ℝ ↦ @decide (p.1 < p.2) (Classical.propDecidable _))
  have hpw := pairwise_sortByFst filt
  have hlt : ∀ p ∈ sortByFst filt, p.1 < p.2 := fun p hp ↦ by
    rw [mem_sortByFst, List.mem_filter] at hp; simpa using hp.2
  have huf : openUnion (sortByFst filt) = openUnion ls := by
    ext x; simp only [openUnion, mem_iUnion, mem_Ioo]
    exact ⟨fun ⟨p, hp, h1, h2⟩ ↦ ⟨p, (List.mem_filter.mp (mem_sortByFst.mp hp)).1, h1, h2⟩,
      fun ⟨p, hp, h1, h2⟩ ↦
        ⟨p, mem_sortByFst.mpr (List.mem_filter.mpr ⟨hp, by simp [lt_trans h1 h2]⟩), h1, h2⟩⟩
  unfold mergeOpenIntervals; cases hs : sortByFst filt with
  | nil => exact ⟨⟨by simp, List.Pairwise.nil⟩, by rw [← huf, hs]⟩
  | cons p rest =>
    rcases p with ⟨c, d⟩; rw [hs, List.pairwise_cons] at hpw
    obtain ⟨hd, hu, _⟩ := mergeSortedAux_props (hlt (c, d) (by simp [hs]))
      (fun q hq ↦ ⟨hpw.1 q hq, hlt q (by simp [hs, hq])⟩) hpw.2
    exact ⟨hd, by rw [hu, ← huf, hs, openUnion_cons]⟩

theorem mergeOpenIntervals_ne_nil {ls : List (ℝ × ℝ)} (h : ∃ p ∈ ls, p.1 < p.2) :
    mergeOpenIntervals ls ≠ [] := by
  rcases h with ⟨p, hp, hlt⟩
  have hm : p ∈ sortByFst (ls.filter fun q : ℝ × ℝ ↦
      @decide (q.1 < q.2) (Classical.propDecidable _)) :=
    mem_sortByFst.mpr (List.mem_filter.mpr ⟨hp, by simp [hlt]⟩)
  unfold mergeOpenIntervals; cases hs : sortByFst (ls.filter fun q : ℝ × ℝ ↦
      @decide (q.1 < q.2) (Classical.propDecidable _)) with
  | nil => simp [hs] at hm | cons q rest => exact mergeSortedAux_ne_nil q.1 q.2 rest

theorem mergeOpenIntervals_lt {ls : List (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ mergeOpenIntervals ls) :
    p.1 < p.2 := (mergeOpenIntervals_core ls).1.1 p hp

theorem mergeOpenIntervals_pairwise (ls : List (ℝ × ℝ)) :
    (mergeOpenIntervals ls).Pairwise (fun p q ↦ p.2 ≤ q.1) := (mergeOpenIntervals_core ls).1.2

theorem mergeOpenIntervals_adj {ls : List (ℝ × ℝ)} {k : ℕ}
    (hk : k + 1 < (mergeOpenIntervals ls).length) :
    (mergeOpenIntervals ls)[k].2 ≤ (mergeOpenIntervals ls)[k + 1].1 :=
  (List.pairwise_iff_getElem.mp (mergeOpenIntervals_pairwise ls)) k (k + 1)
    (Nat.lt_of_succ_lt hk) hk (Nat.lt_succ_self k)

theorem mergeOpenIntervals_union (ls : List (ℝ × ℝ)) :
    (⋃ p ∈ mergeOpenIntervals ls, Ioo p.1 p.2) = ⋃ p ∈ ls, Ioo p.1 p.2 :=
  (mergeOpenIntervals_core ls).2

theorem mergeOpenIntervals_min_len {ls : List (ℝ × ℝ)} {δ : ℝ}
    (h : ∀ p ∈ ls, δ ≤ p.2 - p.1) {p : ℝ × ℝ} (hp : p ∈ mergeOpenIntervals ls) :
    δ ≤ p.2 - p.1 := by
  unfold mergeOpenIntervals at hp
  cases hs : sortByFst (ls.filter fun q : ℝ × ℝ ↦
      @decide (q.1 < q.2) (Classical.propDecidable _)) with
  | nil => simp [hs] at hp
  | cons q rest =>
    rw [hs] at hp
    have hall : ∀ r ∈ q :: rest, δ ≤ r.2 - r.1 := fun r hr ↦
      h r (List.mem_filter.mp (mem_sortByFst.mp (hs ▸ hr))).1
    exact mergeSortedAux_min_len (hall q List.mem_cons_self)
      (fun r hr ↦ hall r (List.mem_cons_of_mem _ hr)) p hp

/-- Connected-component open intervals `(c_k, d_k)` of `⋃ i, (t_i - θ_i, t_i + θ_i)`. -/
@[expose] noncomputable def rifsStripes {L : ℕ} (t θ : Fin L → ℝ) : List (ℝ × ℝ) :=
  mergeOpenIntervals (List.ofFn fun i : Fin L ↦ (t i - θ i, t i + θ i))

/-- Number `M` of connected-component stripes `S_k`. -/
@[expose] noncomputable def rifsStripeCount {L : ℕ} (t θ : Fin L → ℝ) : ℕ :=
  (rifsStripes t θ).length

/-- Left intercept `c_k` of the `k`-th stripe `S_k`. -/
@[expose] noncomputable def stripeLeft {L : ℕ} (t θ : Fin L → ℝ)
    (k : Fin (rifsStripeCount t θ)) : ℝ :=
  (rifsStripes t θ)[k].1

/-- Right intercept `d_k` of the `k`-th stripe `S_k`. -/
@[expose] noncomputable def stripeRight {L : ℕ} (t θ : Fin L → ℝ)
    (k : Fin (rifsStripeCount t θ)) : ℝ :=
  (rifsStripes t θ)[k].2

/-- Minimum perturbation radius `θ_min := min_i θ_i`. -/
def thetaMin {L : ℕ} (θ : Fin L → ℝ) : ℝ := listMin (List.ofFn θ)

/-- Minimum stripe width `w := min_k (d_k - c_k)` (`\label{z45}`(a)). -/
noncomputable def minStripeWidth {L : ℕ} (t θ : Fin L → ℝ) : ℝ :=
  listMin ((rifsStripes t θ).map fun p ↦ p.2 - p.1)

/-- Eastern boundary line `ℓ_k^1(x) = (x - d_k) / a` of stripe `S_k`. -/
noncomputable def ell1 (a d x : ℝ) : ℝ := (x - d) / a

theorem ell1_def (a d x : ℝ) : ell1 a d x = (x - d) / a := by rfl

/-- Western boundary line `ℓ_k^2(x) = (x - c_k) / a` of stripe `S_k`. -/
noncomputable def ell2 (a c x : ℝ) : ℝ := (x - c) / a

theorem ell2_def (a c x : ℝ) : ell2 a c x = (x - c) / a := by rfl

/-- Left endpoint `\widetilde{\alpha} = c_0 / (1 - a)` of `\widetilde{I}`. -/
noncomputable def tildeAlpha {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) : ℝ :=
  match (rifsStripes t θ).head? with | none => 0 | some p => p.1 / (1 - a)

/-- Right endpoint `\widetilde{\beta} = d_{M-1} / (1 - a)` of `\widetilde{I}`. -/
noncomputable def tildeBeta {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) : ℝ :=
  match (rifsStripes t θ).getLast? with | none => 0 | some p => p.2 / (1 - a)

theorem thetaMin_le {L : ℕ} (θ : Fin L → ℝ) (i : Fin L) : thetaMin θ ≤ θ i :=
  listMin_le (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem thetaMin_pos {L : ℕ} (hL : 0 < L) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) : 0 < thetaMin θ := by
  have hne : List.ofFn θ ≠ [] := fun h ↦ by have := congrArg List.length h; simp at this; omega
  rcases List.mem_ofFn.mp (listMin_mem hne) with ⟨i, hi⟩; unfold thetaMin; rw [← hi]; exact hθ i

theorem rifsStripeCount_pos {L : ℕ} (hL : 0 < L) (t : Fin L → ℝ) {θ : Fin L → ℝ}
    (hθ : ∀ i, 0 < θ i) : 0 < rifsStripeCount t θ :=
  List.length_pos_of_ne_nil (mergeOpenIntervals_ne_nil
    ⟨_, List.mem_ofFn.mpr ⟨⟨0, hL⟩, rfl⟩, by linarith [hθ ⟨0, hL⟩]⟩)

theorem stripeLeft_lt_stripeRight {L : ℕ} (t θ : Fin L → ℝ) (k : Fin (rifsStripeCount t θ)) :
    stripeLeft t θ k < stripeRight t θ k := mergeOpenIntervals_lt (List.getElem_mem k.isLt)

theorem stripeRight_le_stripeLeft_succ {L : ℕ} (t θ : Fin L → ℝ) {k : ℕ}
    (hk : k + 1 < rifsStripeCount t θ) :
    stripeRight t θ ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ stripeLeft t θ ⟨k + 1, hk⟩ :=
  mergeOpenIntervals_adj hk

theorem iUnion_stripe_Ioo_eq {L : ℕ} (t θ : Fin L → ℝ) :
    (⋃ k : Fin (rifsStripeCount t θ), Ioo (stripeLeft t θ k) (stripeRight t θ k)) =
      ⋃ i : Fin L, Ioo (t i - θ i) (t i + θ i) := by
  have h := mergeOpenIntervals_union (List.ofFn fun i : Fin L ↦ (t i - θ i, t i + θ i))
  ext x; simp only [mem_iUnion, mem_Ioo]
  refine ⟨fun ⟨k, h1, h2⟩ ↦ ?_, fun ⟨i, h1, h2⟩ ↦ ?_⟩
  · have hx : x ∈ ⋃ p ∈ rifsStripes t θ, Ioo p.1 p.2 :=
      mem_iUnion₂.mpr ⟨_, List.getElem_mem k.isLt, h1, h2⟩
    rw [rifsStripes, h] at hx; simp only [mem_iUnion, List.mem_ofFn, mem_Ioo] at hx
    rcases hx with ⟨_, ⟨i, rfl⟩, h1', h2'⟩; exact ⟨i, h1', h2'⟩
  · have hx : x ∈ ⋃ p ∈ List.ofFn (fun i : Fin L ↦ (t i - θ i, t i + θ i)), Ioo p.1 p.2 :=
      mem_iUnion₂.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, h1, h2⟩
    rw [← h] at hx; simp only [mem_iUnion, mem_Ioo] at hx
    rcases hx with ⟨p, hp, h1', h2'⟩; rcases List.getElem_of_mem hp with ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, h1', h2'⟩

theorem two_mul_thetaMin_le_stripe_width {L : ℕ} (t θ : Fin L → ℝ)
    (k : Fin (rifsStripeCount t θ)) : 2 * thetaMin θ ≤ stripeRight t θ k - stripeLeft t θ k :=
  mergeOpenIntervals_min_len (fun _ hp ↦ by
    rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩; linarith [thetaMin_le θ i]) (List.getElem_mem k.isLt)

theorem minStripeWidth_le {L : ℕ} (t θ : Fin L → ℝ) (k : Fin (rifsStripeCount t θ)) :
    minStripeWidth t θ ≤ stripeRight t θ k - stripeLeft t θ k :=
  listMin_le (List.mem_map.mpr ⟨(rifsStripes t θ)[k], List.getElem_mem k.isLt, rfl⟩)

theorem two_mul_thetaMin_le_minStripeWidth {L : ℕ} (hL : 0 < L) (t : Fin L → ℝ) {θ : Fin L → ℝ}
    (hθ : ∀ i, 0 < θ i) : 2 * thetaMin θ ≤ minStripeWidth t θ := by
  have hne : ((rifsStripes t θ).map fun p ↦ p.2 - p.1) ≠ [] := by
    simp [List.ne_nil_of_length_pos (rifsStripeCount_pos hL t hθ)]
  rcases List.mem_map.mp (listMin_mem hne) with ⟨_, hp, hpeq⟩
  rcases List.getElem_of_mem hp with ⟨k, hk, rfl⟩
  unfold minStripeWidth; rw [← hpeq]; exact two_mul_thetaMin_le_stripe_width t θ ⟨k, hk⟩

theorem minStripeWidth_pos {L : ℕ} (hL : 0 < L) (t : Fin L → ℝ) {θ : Fin L → ℝ}
    (hθ : ∀ i, 0 < θ i) : 0 < minStripeWidth t θ :=
  lt_of_lt_of_le (by linarith [thetaMin_pos hL hθ]) (two_mul_thetaMin_le_minStripeWidth hL t hθ)

private lemma rifsStripes_endpoints {L : ℕ} (hL : 0 < L) (t : Fin L → ℝ) {θ : Fin L → ℝ}
    (hθ : ∀ i, 0 < θ i) :
    (∀ i, stripeLeft t θ ⟨0, rifsStripeCount_pos hL t hθ⟩ ≤ t i - θ i) ∧
    (∃ i, stripeLeft t θ ⟨0, rifsStripeCount_pos hL t hθ⟩ = t i - θ i) ∧
    (∀ i, t i + θ i ≤ stripeRight t θ ⟨rifsStripeCount t θ - 1,
      Nat.sub_lt (rifsStripeCount_pos hL t hθ) zero_lt_one⟩) ∧
    (∃ i, stripeRight t θ ⟨rifsStripeCount t θ - 1,
      Nat.sub_lt (rifsStripeCount_pos hL t hθ) zero_lt_one⟩ = t i + θ i) := by
  have hM := rifsStripeCount_pos hL t hθ; have hlast := Nat.sub_lt hM zero_lt_one
  have hd := (mergeOpenIntervals_core (List.ofFn fun i : Fin L ↦ (t i - θ i, t i + θ i))).1
  have hu : openUnion (rifsStripes t θ) = ⋃ i : Fin L, Ioo (t i - θ i) (t i + θ i) := by
    rw [← iUnion_stripe_Ioo_eq]; ext x
    simp [mem_openUnion_iff_getElem, stripeLeft, stripeRight, rifsStripeCount]
  have hbound : ∀ i : Fin L, stripeLeft t θ ⟨0, hM⟩ ≤ t i - θ i ∧
      t i + θ i ≤ stripeRight t θ ⟨rifsStripeCount t θ - 1, hlast⟩ := fun i ↦ by
    obtain ⟨p, hp, h1, h2⟩ := Ioo_subset_component_of_subset_openUnion hd
      (show t i - θ i < t i + θ i by linarith [hθ i]) fun _ hx ↦ hu.symm ▸ mem_iUnion.mpr ⟨i, hx⟩
    rcases List.getElem_of_mem hp with ⟨k, hk, rfl⟩
    exact ⟨le_trans (getElem_fst_mono hd hM hk (Nat.zero_le k)) h1,
      le_trans h2 (getElem_snd_mono hd hk hlast (Nat.le_sub_one_of_lt hk))⟩
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  refine ⟨fun i ↦ (hbound i).1, ?_, fun i ↦ (hbound i).2, ?_⟩
  · obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_min_image (fun i ↦ t i - θ i) hne
    refine ⟨i₀, le_antisymm (hbound i₀).1 ?_⟩; by_contra hlt; push Not at hlt
    have hm : stripeLeft t θ ⟨0, hM⟩ < min (t i₀ - θ i₀) (stripeRight t θ ⟨0, hM⟩) :=
      lt_min hlt (stripeLeft_lt_stripeRight t θ ⟨0, hM⟩)
    have hmr := min_le_right (t i₀ - θ i₀) (stripeRight t θ ⟨0, hM⟩)
    have hx : (stripeLeft t θ ⟨0, hM⟩ + min (t i₀ - θ i₀) (stripeRight t θ ⟨0, hM⟩)) / 2 ∈
        ⋃ i : Fin L, Ioo (t i - θ i) (t i + θ i) :=
      (iUnion_stripe_Ioo_eq t θ).symm ▸ mem_iUnion.mpr ⟨⟨0, hM⟩, by linarith, by linarith⟩
    rcases mem_iUnion.mp hx with ⟨i, hi1, _⟩
    linarith [hi₀ i (Finset.mem_univ i), min_le_left (t i₀ - θ i₀) (stripeRight t θ ⟨0, hM⟩)]
  · obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image (fun i ↦ t i + θ i) hne
    refine ⟨i₀, le_antisymm ?_ (hbound i₀).2⟩; by_contra hlt; push Not at hlt
    have hm : max (t i₀ + θ i₀) (stripeLeft t θ ⟨rifsStripeCount t θ - 1, hlast⟩) <
        stripeRight t θ ⟨rifsStripeCount t θ - 1, hlast⟩ :=
      max_lt hlt (stripeLeft_lt_stripeRight t θ ⟨rifsStripeCount t θ - 1, hlast⟩)
    have hmr := le_max_right (t i₀ + θ i₀) (stripeLeft t θ ⟨rifsStripeCount t θ - 1, hlast⟩)
    have hx : (max (t i₀ + θ i₀) (stripeLeft t θ ⟨rifsStripeCount t θ - 1, hlast⟩) +
        stripeRight t θ ⟨rifsStripeCount t θ - 1, hlast⟩) / 2 ∈
        ⋃ i : Fin L, Ioo (t i - θ i) (t i + θ i) :=
      (iUnion_stripe_Ioo_eq t θ).symm ▸
        mem_iUnion.mpr ⟨⟨rifsStripeCount t θ - 1, hlast⟩, by linarith, by linarith⟩
    rcases mem_iUnion.mp hx with ⟨i, _, hi2⟩
    linarith [hi₀ i (Finset.mem_univ i),
      le_max_left (t i₀ + θ i₀) (stripeLeft t θ ⟨rifsStripeCount t θ - 1, hlast⟩)]

theorem tildeAlpha_eq {L : ℕ} (hL : 0 < L) (a : ℝ) (t : Fin L → ℝ) {θ : Fin L → ℝ}
    (hθ : ∀ i, 0 < θ i) :
    tildeAlpha a t θ = stripeLeft t θ ⟨0, rifsStripeCount_pos hL t hθ⟩ / (1 - a) := by
  have hne := List.ne_nil_of_length_pos (rifsStripeCount_pos hL t hθ)
  unfold tildeAlpha stripeLeft; rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero]; rfl

theorem tildeBeta_eq {L : ℕ} (hL : 0 < L) (a : ℝ) (t : Fin L → ℝ) {θ : Fin L → ℝ}
    (hθ : ∀ i, 0 < θ i) :
    tildeBeta a t θ = stripeRight t θ
      ⟨rifsStripeCount t θ - 1, Nat.sub_lt (rifsStripeCount_pos hL t hθ) zero_lt_one⟩ /
      (1 - a) := by
  have hne := List.ne_nil_of_length_pos (rifsStripeCount_pos hL t hθ)
  unfold tildeBeta stripeRight; rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]; rfl

theorem ell2_tildeAlpha {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) :
    ell2 a (stripeLeft t θ ⟨0, rifsStripeCount_pos hL t hθ⟩) (tildeAlpha a t θ) =
      tildeAlpha a t θ := by
  rw [ell2, tildeAlpha_eq hL a t hθ]; have : 1 - a ≠ 0 := by linarith
  have : a ≠ 0 := ne_of_gt ha0; field_simp; ring

theorem ell1_tildeBeta {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) :
    ell1 a (stripeRight t θ
      ⟨rifsStripeCount t θ - 1, Nat.sub_lt (rifsStripeCount_pos hL t hθ) zero_lt_one⟩)
      (tildeBeta a t θ) = tildeBeta a t θ := by
  rw [ell1, tildeBeta_eq hL a t hθ]; have : 1 - a ≠ 0 := by linarith
  have : a ≠ 0 := ne_of_gt ha0; field_simp; ring

theorem mul_tildeAlpha_add_stripeLeft_zero {L : ℕ} (hL : 0 < L) {a : ℝ} (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) :
    a * tildeAlpha a t θ + stripeLeft t θ ⟨0, rifsStripeCount_pos hL t hθ⟩ = tildeAlpha a t θ := by
  rw [tildeAlpha_eq hL a t hθ, ← mul_div_assoc, div_add' _ _ _ (by linarith : 1 - a ≠ 0)]
  congr 1; ring

theorem mul_tildeBeta_add_stripeRight_last {L : ℕ} (hL : 0 < L) {a : ℝ} (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) :
    a * tildeBeta a t θ + stripeRight t θ
      ⟨rifsStripeCount t θ - 1, Nat.sub_lt (rifsStripeCount_pos hL t hθ) zero_lt_one⟩ =
      tildeBeta a t θ := by
  rw [tildeBeta_eq hL a t hθ, ← mul_div_assoc, div_add' _ _ _ (by linarith : 1 - a ≠ 0)]
  congr 1; ring

theorem tildeAlpha_lt_tildeBeta {L : ℕ} (hL : 0 < L) {a : ℝ} (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i) : tildeAlpha a t θ < tildeBeta a t θ := by
  rw [tildeAlpha_eq hL a t hθ, tildeBeta_eq hL a t hθ]
  have hM := rifsStripeCount_pos hL t hθ
  exact div_lt_div_of_pos_right (lt_of_lt_of_le (stripeLeft_lt_stripeRight t θ ⟨0, hM⟩)
    (getElem_snd_mono (mergeOpenIntervals_core _).1 hM (Nat.sub_lt hM zero_lt_one) (Nat.zero_le _)))
    (by linarith)

/-- Containment of `[tildeAlpha, tildeBeta]` inside any supporting interval `[α, β]`. -/
theorem tilde_subset_supporting_interval {L : ℕ} (hL : 0 < L) {a α β : ℝ} (ha1 : a < 1)
    (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i)
    (hα : ∀ i, α ≤ a * α + t i - θ i) (hβ : ∀ i, a * β + t i + θ i ≤ β) :
    α ≤ tildeAlpha a t θ ∧ tildeBeta a t θ ≤ β := by
  obtain ⟨_, ⟨i₁, hi₁⟩, _, ⟨i₂, hi₂⟩⟩ := rifsStripes_endpoints hL t hθ
  rw [tildeAlpha_eq hL a t hθ, tildeBeta_eq hL a t hθ, hi₁, hi₂]
  have h1a : 0 < 1 - a := by linarith
  exact ⟨(le_div_iff₀ h1a).mpr (by linarith [hα i₁]), (div_le_iff₀ h1a).mpr (by linarith [hβ i₂])⟩

/-! ### Part 2: Operator `rifsPsi`, iterates `V_m`, stabilization, and pre-type space `T(0)` -/

/-- Forward image operator `\Psi`. -/
def rifsPsi {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (H : Set ℝ) : Set ℝ :=
  ⋃ y ∈ H, ⋃ i : Fin L, Ioo (a * y + t i - θ i) (a * y + t i + θ i)

/-- Claim `\label{z65}`(a): image of a singleton under `\Psi`. -/
theorem rifsPsi_singleton {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (y : ℝ) :
    rifsPsi a t θ {y} = ⋃ i : Fin L, Ioo (a * y + t i - θ i) (a * y + t i + θ i) := by
  simp [rifsPsi]

/-- Claim `\label{z65}`(c): monotonicity of `\Psi`. -/
theorem rifsPsi_mono {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) {A B : Set ℝ} (hAB : A ⊆ B) :
    rifsPsi a t θ A ⊆ rifsPsi a t θ B := biUnion_subset_biUnion_left hAB

/-- Claim `\label{z65}`(d): `\Psi(H)` is open. -/
theorem isOpen_rifsPsi {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (H : Set ℝ) : IsOpen (rifsPsi a t θ H) :=
  isOpen_biUnion fun _ _ ↦ isOpen_iUnion fun _ ↦ isOpen_Ioo

theorem rifsPsi_eq_biUnion_stripes {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (H : Set ℝ) :
    rifsPsi a t θ H = ⋃ y ∈ H, ⋃ s ∈ rifsStripes t θ, Ioo (a * y + s.1) (a * y + s.2) := by
  have h := mergeOpenIntervals_union (List.ofFn fun i : Fin L ↦ (t i - θ i, t i + θ i))
  ext x; simp only [rifsPsi, mem_iUnion, mem_Ioo]
  refine ⟨fun ⟨y, hy, i, h1, h2⟩ ↦ ?_, fun ⟨y, hy, s, hs, h1, h2⟩ ↦ ?_⟩
  · have hm : x - a * y ∈ ⋃ p ∈ List.ofFn (fun i : Fin L ↦ (t i - θ i, t i + θ i)),
        Ioo p.1 p.2 := mem_iUnion₂.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, by linarith, by linarith⟩
    rw [← h] at hm; simp only [mem_iUnion, mem_Ioo] at hm
    rcases hm with ⟨s, hs, h1', h2'⟩; exact ⟨y, hy, s, hs, by linarith, by linarith⟩
  · have hm : x - a * y ∈ ⋃ p ∈ rifsStripes t θ, Ioo p.1 p.2 :=
      mem_iUnion₂.mpr ⟨s, hs, by linarith, by linarith⟩
    rw [rifsStripes, h] at hm; simp only [mem_iUnion, List.mem_ofFn, mem_Ioo] at hm
    rcases hm with ⟨_, ⟨i, rfl⟩, h1', h2'⟩; exact ⟨y, hy, i, by linarith, by linarith⟩

lemma biUnion_Ioo_affine {a u v c d : ℝ} (ha0 : 0 < a) (huv : u < v) (hcd : c < d) :
    (⋃ y ∈ Ioo u v, Ioo (a * y + c) (a * y + d)) = Ioo (a * u + c) (a * v + d) := by
  ext x; simp only [mem_iUnion, mem_Ioo]
  refine ⟨fun ⟨y, ⟨hy1, hy2⟩, hx1, hx2⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨hx1, hx2⟩ ↦ ?_⟩
  have hlr : max u ((x - d) / a) < min v ((x - c) / a) := max_lt_iff.mpr
    ⟨lt_min huv ((lt_div_iff₀ ha0).mpr (by linarith)),
     lt_min ((div_lt_iff₀ ha0).mpr (by linarith)) (div_lt_div_of_pos_right (by linarith) ha0)⟩
  have hm1 : (max u ((x - d) / a) + min v ((x - c) / a)) / 2 < (x - c) / a := by
    linarith [min_le_right v ((x - c) / a)]
  have hm2 : (x - d) / a < (max u ((x - d) / a) + min v ((x - c) / a)) / 2 := by
    linarith [le_max_right u ((x - d) / a)]
  exact ⟨(max u ((x - d) / a) + min v ((x - c) / a)) / 2,
    ⟨by linarith [le_max_left u ((x - d) / a)], by linarith [min_le_left v ((x - c) / a)]⟩,
    by linarith [(lt_div_iff₀ ha0).mp hm1], by linarith [(div_lt_iff₀ ha0).mp hm2]⟩

theorem rifsPsi_Ioo {L : ℕ} {a u v : ℝ} (ha0 : 0 < a) (huv : u < v) (t θ : Fin L → ℝ) :
    rifsPsi a t θ (Ioo u v) = ⋃ s ∈ rifsStripes t θ, Ioo (a * u + s.1) (a * v + s.2) := by
  rw [rifsPsi_eq_biUnion_stripes]; ext x; simp only [mem_iUnion]
  exact ⟨fun ⟨y, hy, s, hs, hx⟩ ↦ ⟨s, hs,
      (biUnion_Ioo_affine ha0 huv (mergeOpenIntervals_lt hs)).symm ▸ mem_iUnion₂.mpr ⟨y, hy, hx⟩⟩,
    fun ⟨s, hs, hx⟩ ↦ by
      rw [← biUnion_Ioo_affine ha0 huv (mergeOpenIntervals_lt hs)] at hx
      rcases mem_iUnion₂.mp hx with ⟨y, hy, hxy⟩; exact ⟨y, hy, s, hs, hxy⟩⟩

/-- Level-`m` iterate `V_m := \Psi^m((\widetilde{\alpha}, \widetilde{\beta}))`. -/
noncomputable def preTypeIter {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (m : ℕ) : Set ℝ :=
  (rifsPsi a t θ)^[m] (Ioo (tildeAlpha a t θ) (tildeBeta a t θ))

/-- Sorted list of connected-component open intervals `\mathcal{G}_m` of `V_m`. -/
noncomputable def preTypeIterIntervals {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) :
    ℕ → List (ℝ × ℝ)
  | 0 => [(tildeAlpha a t θ, tildeBeta a t θ)]
  | m + 1 => mergeOpenIntervals ((preTypeIterIntervals a t θ m).flatMap fun p ↦
      (rifsStripes t θ).map fun s ↦ (a * p.1 + s.1, a * p.2 + s.2))

theorem preTypeIterIntervals_zero {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) :
    preTypeIterIntervals a t θ 0 = [(tildeAlpha a t θ, tildeBeta a t θ)] := by rfl

/-- Sorted list of level-`(m + 1)` red closed intervals `\mathcal{R}_{m+1}`. -/
noncomputable def redIntervals {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (m : ℕ) : List (ℝ × ℝ) :=
  redIntervalsAux (preTypeIter a t θ m) (preTypeIterIntervals a t θ (m + 1))

/-- Stabilization time `N_0 := inf { m ∈ ℕ : V_m \ V_{m+1} = ∅ }`. -/
noncomputable def stabilizationTime {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) : ℕ :=
  @dite _ (∃ m : ℕ, preTypeIter a t θ m \ preTypeIter a t θ (m + 1) = ∅)
    (Classical.propDecidable _) (fun h ↦ Nat.find h) (fun _ ↦ 0)

/-- The pre-type space `T(0) := V_{N_0}`. -/
noncomputable def preTypeSpace {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) : Set ℝ :=
  preTypeIter a t θ (stabilizationTime a t θ)

theorem preTypeSpace_def {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) :
    preTypeSpace a t θ = preTypeIter a t θ (stabilizationTime a t θ) := by rfl

theorem preTypeIter_zero {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) :
    preTypeIter a t θ 0 = Ioo (tildeAlpha a t θ) (tildeBeta a t θ) := by simp [preTypeIter]

theorem preTypeIter_succ {L : ℕ} (a : ℝ) (t θ : Fin L → ℝ) (m : ℕ) :
    preTypeIter a t θ (m + 1) = rifsPsi a t θ (preTypeIter a t θ m) :=
  Function.iterate_succ_apply' (rifsPsi a t θ) m _

lemma Ioo_affine_subset_preTypeIter_succ {L : ℕ} {a : ℝ} (ha0 : 0 < a) (t θ : Fin L → ℝ)
    {m : ℕ} {u v : ℝ} (huv : u < v) (hsub : Ioo u v ⊆ preTypeIter a t θ m) {s : ℝ × ℝ}
    (hs : s ∈ rifsStripes t θ) : Ioo (a * u + s.1) (a * v + s.2) ⊆ preTypeIter a t θ (m + 1) := by
  intro z hz; rw [← biUnion_Ioo_affine ha0 huv (mergeOpenIntervals_lt hs)] at hz
  rcases mem_iUnion₂.mp hz with ⟨w, hw, hzw⟩
  rw [preTypeIter_succ, rifsPsi_eq_biUnion_stripes]
  exact mem_iUnion₂.mpr ⟨w, hsub hw, mem_iUnion₂.mpr ⟨s, hs, hzw⟩⟩

section PreTypeTheory
variable {L : ℕ} (hL : 0 < L) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
  (t : Fin L → ℝ) {θ : Fin L → ℝ} (hθ : ∀ i, 0 < θ i)
include hL ha0 ha1 hθ

/-- Claim `\label{z65}`(b): `\Psi` maps subsets of `[\widetilde{\alpha}, \widetilde{\beta}]`
into `(\widetilde{\alpha}, \widetilde{\beta})`. -/
theorem rifsPsi_subset_Ioo_tilde {H : Set ℝ}
    (hH : H ⊆ Icc (tildeAlpha a t θ) (tildeBeta a t θ)) :
    rifsPsi a t θ H ⊆ Ioo (tildeAlpha a t θ) (tildeBeta a t θ) := by
  obtain ⟨hc0, _, hdM, _⟩ := rifsStripes_endpoints hL t hθ
  have hα := mul_tildeAlpha_add_stripeLeft_zero hL ha1 t hθ
  have hβ := mul_tildeBeta_add_stripeRight_last hL ha1 t hθ
  intro x hx; simp only [rifsPsi, mem_iUnion, mem_Ioo] at hx
  rcases hx with ⟨y, hy, i, hx1, hx2⟩; obtain ⟨hy1, hy2⟩ := hH hy
  exact ⟨by nlinarith [hc0 i], by nlinarith [hdM i]⟩

theorem preTypeIter_succ_subset (m : ℕ) : preTypeIter a t θ (m + 1) ⊆ preTypeIter a t θ m := by
  induction m with
  | zero => rw [preTypeIter_succ, preTypeIter_zero]
            exact rifsPsi_subset_Ioo_tilde hL ha0 ha1 t hθ Ioo_subset_Icc_self
  | succ m ih =>
    rw [preTypeIter_succ a t θ (m + 1)]; rw [preTypeIter_succ a t θ m] at ih ⊢
    exact rifsPsi_mono a t θ ih

theorem preTypeIter_antitone {m n : ℕ} (hmn : m ≤ n) :
    preTypeIter a t θ n ⊆ preTypeIter a t θ m := by
  induction hmn with
  | refl => exact Subset.rfl
  | step _ ih => exact Subset.trans (preTypeIter_succ_subset hL ha0 ha1 t hθ _) ih

lemma preTypeIterIntervals_props (m : ℕ) :
    IsDisjointOpenList (preTypeIterIntervals a t θ m) ∧
    preTypeIterIntervals a t θ m ≠ [] ∧
    openUnion (preTypeIterIntervals a t θ m) = preTypeIter a t θ m := by
  induction m with
  | zero =>
    exact ⟨⟨by simp [preTypeIterIntervals, tildeAlpha_lt_tildeBeta hL ha1 t hθ],
      by simp [preTypeIterIntervals]⟩, List.cons_ne_nil _ _,
      by simp [preTypeIterIntervals, openUnion, preTypeIter_zero]⟩
  | succ m ih =>
    obtain ⟨hdisj, hne, hunion⟩ := ih
    have hcore := mergeOpenIntervals_core ((preTypeIterIntervals a t θ m).flatMap fun p ↦
      (rifsStripes t θ).map fun s ↦ (a * p.1 + s.1, a * p.2 + s.2))
    refine ⟨hcore.1, ?_, ?_⟩
    · rcases List.exists_mem_of_ne_nil _ hne with ⟨p, hp⟩
      have hs : (rifsStripes t θ)[0]'(rifsStripeCount_pos hL t hθ) ∈ rifsStripes t θ :=
        List.getElem_mem _
      refine mergeOpenIntervals_ne_nil
        ⟨_, List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨_, hs, rfl⟩⟩,
          by dsimp only; nlinarith [hdisj.1 p hp, mergeOpenIntervals_lt hs]⟩
    · rw [preTypeIter_succ, ← hunion]
      change openUnion (mergeOpenIntervals _) = rifsPsi a t θ (openUnion _)
      rw [hcore.2]; ext x
      simp only [openUnion, rifsPsi_eq_biUnion_stripes, mem_iUnion, List.mem_flatMap, List.mem_map]
      refine ⟨fun ⟨_, ⟨p, hp, s, hs, rfl⟩, hx⟩ ↦ by
          rw [← biUnion_Ioo_affine ha0 (hdisj.1 p hp) (mergeOpenIntervals_lt hs)] at hx
          rcases mem_iUnion₂.mp hx with ⟨y, hy, hxy⟩; exact ⟨y, ⟨p, hp, hy⟩, s, hs, hxy⟩,
        fun ⟨y, ⟨p, hp, hyp⟩, s, hs, hxy⟩ ↦ ⟨_, ⟨p, hp, s, hs, rfl⟩,
          (biUnion_Ioo_affine ha0 (hdisj.1 p hp) (mergeOpenIntervals_lt hs)).symm ▸
            mem_iUnion₂.mpr ⟨y, hyp, hxy⟩⟩⟩

/-- `V_m` equals the union of its canonical open component intervals (`\mathcal{G}_m`). -/
theorem preTypeIter_eq_biUnion_intervals (m : ℕ) :
    preTypeIter a t θ m = ⋃ p ∈ preTypeIterIntervals a t θ m, Ioo p.1 p.2 :=
  (preTypeIterIntervals_props hL ha0 ha1 t hθ m).2.2.symm

private lemma sdiff_shrunk_of_red_decomp {m : ℕ}
    (hdiff : preTypeIter a t θ m \ preTypeIter a t θ (m + 1) =
      ⋃ r ∈ redIntervals a t θ m, Icc r.1 r.2)
    (hred : ∀ r ∈ redIntervals a t θ m,
      (∃ c ∈ preTypeIterIntervals a t θ m, c.1 < r.1 ∧ r.2 < c.2) ∧
      (∃ q₁ ∈ preTypeIterIntervals a t θ (m + 1), q₁.2 = r.1) ∧
      (∃ q₂ ∈ preTypeIterIntervals a t θ (m + 1), q₂.1 = r.2))
    {x : ℝ} (hx : x ∈ preTypeIter a t θ (m + 1) \ preTypeIter a t θ (m + 2)) :
    ∃ r ∈ redIntervals a t θ m, ∃ s ∈ rifsStripes t θ,
      a * r.1 + s.2 ≤ x ∧ x ≤ a * r.2 + s.1 := by
  obtain ⟨hxm1, hnxm2⟩ := hx
  rw [preTypeIter_succ, rifsPsi_eq_biUnion_stripes] at hxm1; simp only [mem_iUnion] at hxm1
  rcases hxm1 with ⟨y, hym, s, hs, hx1, hx2⟩
  have hynot : y ∉ preTypeIter a t θ (m + 1) := fun hym1 ↦ hnxm2 (by
    rw [preTypeIter_succ, rifsPsi_eq_biUnion_stripes]
    exact mem_iUnion₂.mpr ⟨y, hym1, mem_iUnion₂.mpr ⟨s, hs, hx1, hx2⟩⟩)
  have hy_diff : y ∈ ⋃ r ∈ redIntervals a t θ m, Icc r.1 r.2 := hdiff ▸ ⟨hym, hynot⟩
  simp only [mem_iUnion, mem_Icc] at hy_diff; rcases hy_diff with ⟨r, hr, hry1, hry2⟩
  obtain ⟨_, ⟨q₁, hq₁, hq₁_eq⟩, ⟨q₂, hq₂, hq₂_eq⟩⟩ := hred r hr
  obtain ⟨hd1, _, hu1⟩ := preTypeIterIntervals_props hL ha0 ha1 t hθ (m + 1)
  have hq₁_lt : q₁.1 < r.1 := hq₁_eq ▸ hd1.1 q₁ hq₁
  have hq₂_lt : r.2 < q₂.2 := hq₂_eq ▸ hd1.1 q₂ hq₂
  refine ⟨r, hr, s, hs, ?_, ?_⟩
  · by_contra hlt; push Not at hlt
    exact hnxm2 (Ioo_affine_subset_preTypeIter_succ ha0 t θ hq₁_lt
      (hu1 ▸ hq₁_eq ▸ fun _ hz ↦ mem_iUnion₂.mpr ⟨q₁, hq₁, hz⟩) hs ⟨by nlinarith, hlt⟩)
  · by_contra hlt; push Not at hlt
    exact hnxm2 (Ioo_affine_subset_preTypeIter_succ ha0 t θ hq₂_lt
      (hu1 ▸ hq₂_eq ▸ fun _ hz ↦ mem_iUnion₂.mpr ⟨q₂, hq₂, hz⟩) hs ⟨hlt, by nlinarith⟩)

private lemma preTypeIter_endpoint_preservation :
    ∀ m : ℕ, ∀ p ∈ preTypeIterIntervals a t θ m,
      ∃ δ > 0, Ioo p.1 (p.1 + δ) ⊆ preTypeIter a t θ (m + 1) ∧
        Ioo (p.2 - δ) p.2 ⊆ preTypeIter a t θ (m + 1)
  | 0 => by
    intro p hp; simp only [preTypeIterIntervals, List.mem_singleton] at hp; subst hp
    have hM := rifsStripeCount_pos hL t hθ; have hlast := Nat.sub_lt hM zero_lt_one
    have hαβ := tildeAlpha_lt_tildeBeta hL ha1 t hθ
    have hα := mul_tildeAlpha_add_stripeLeft_zero hL ha1 t hθ
    have hβ := mul_tildeBeta_add_stripeRight_last hL ha1 t hθ
    have hs0 := stripeLeft_lt_stripeRight t θ ⟨0, hM⟩
    have hsM := stripeLeft_lt_stripeRight t θ ⟨rifsStripeCount t θ - 1, hlast⟩
    let δ₁ := a * tildeBeta a t θ + stripeRight t θ ⟨0, hM⟩ - tildeAlpha a t θ
    let δ₂ := tildeBeta a t θ -
      (a * tildeAlpha a t θ + stripeLeft t θ ⟨rifsStripeCount t θ - 1, hlast⟩)
    refine ⟨min δ₁ δ₂, lt_min (by nlinarith) (by nlinarith),
      fun x ⟨hx1, hx2⟩ ↦ Ioo_affine_subset_preTypeIter_succ ha0 t θ hαβ Subset.rfl
        (List.getElem_mem hM)
        ⟨by change a * tildeAlpha a t θ + stripeLeft t θ ⟨0, hM⟩ < x; linarith,
         by change x < a * tildeBeta a t θ + stripeRight t θ ⟨0, hM⟩
            linarith [min_le_left δ₁ δ₂]⟩,
      fun x ⟨hx1, hx2⟩ ↦ Ioo_affine_subset_preTypeIter_succ ha0 t θ hαβ Subset.rfl
        (List.getElem_mem hlast)
        ⟨by change a * tildeAlpha a t θ + stripeLeft t θ ⟨rifsStripeCount t θ - 1, hlast⟩ < x
            linarith [min_le_right δ₁ δ₂],
         by change x < a * tildeBeta a t θ + stripeRight t θ ⟨rifsStripeCount t θ - 1, hlast⟩
            linarith⟩⟩
  | m + 1 => by
    have ih := preTypeIter_endpoint_preservation m
    obtain ⟨hdm, _, hum⟩ := preTypeIterIntervals_props hL ha0 ha1 t hθ m
    obtain ⟨hdm1, _, hum1⟩ := preTypeIterIntervals_props hL ha0 ha1 t hθ (m + 1)
    obtain ⟨hdiff, hred⟩ := nested_openUnion_red hdm1 fun p hp ↦ by rw [hum1]; exact ih p hp
    have hdiff' : preTypeIter a t θ m \ preTypeIter a t θ (m + 1) =
        ⋃ r ∈ redIntervals a t θ m, Icc r.1 r.2 := by simpa [redIntervals, hum, hum1] using hdiff
    have hred' : ∀ r ∈ redIntervals a t θ m,
        (∃ c ∈ preTypeIterIntervals a t θ m, c.1 < r.1 ∧ r.2 < c.2) ∧
        (∃ q₁ ∈ preTypeIterIntervals a t θ (m + 1), q₁.2 = r.1) ∧
        (∃ q₂ ∈ preTypeIterIntervals a t θ (m + 1), q₂.1 = r.2) :=
      fun r hr ↦ (hred r (by simpa [redIntervals, hum] using hr)).2
    have hmargin : ∀ x ∈ preTypeIter a t θ (m + 1) \ preTypeIter a t θ (m + 2),
        Icc (x - 2 * thetaMin θ) (x + 2 * thetaMin θ) ⊆ preTypeIter a t θ (m + 1) := fun x hx ↦ by
      obtain ⟨r, hr, s, hs, hx1, hx2⟩ :=
        sdiff_shrunk_of_red_decomp hL ha0 ha1 t hθ hdiff' hred' hx
      obtain ⟨⟨c, hc, hc1, hc2⟩, _, _⟩ := hred' r hr
      rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩
      have hsw : 2 * thetaMin θ ≤ (rifsStripes t θ)[k].2 - (rifsStripes t θ)[k].1 :=
        two_mul_thetaMin_le_stripe_width t θ ⟨k, hk⟩
      exact fun z ⟨hz1, hz2⟩ ↦ Ioo_affine_subset_preTypeIter_succ ha0 t θ (hdm.1 c hc)
        (hum ▸ fun _ hz ↦ mem_iUnion₂.mpr ⟨c, hc, hz⟩) (List.getElem_mem hk)
        ⟨by nlinarith, by nlinarith⟩
    intro p hp; have hplt := hdm1.1 p hp; have hθmin := thetaMin_pos hL hθ
    refine ⟨min (p.2 - p.1) (2 * thetaMin θ), lt_min (by linarith) (by linarith), ?_, ?_⟩
    · intro x ⟨hx1, hx2⟩; by_contra hnxm2
      have hxm1 : x ∈ preTypeIter a t θ (m + 1) := hum1 ▸ mem_iUnion₂.mpr
        ⟨p, hp, hx1, by linarith [min_le_left (p.2 - p.1) (2 * thetaMin θ)]⟩
      exact (endpoint_not_mem_openUnion hdm1 hp).1 (hum1.symm ▸ hmargin x ⟨hxm1, hnxm2⟩
        ⟨by linarith [min_le_right (p.2 - p.1) (2 * thetaMin θ)], by linarith⟩)
    · intro x ⟨hx1, hx2⟩; by_contra hnxm2
      have hxm1 : x ∈ preTypeIter a t θ (m + 1) := hum1 ▸ mem_iUnion₂.mpr
        ⟨p, hp, by linarith [min_le_left (p.2 - p.1) (2 * thetaMin θ)], hx2⟩
      exact (endpoint_not_mem_openUnion hdm1 hp).2 (hum1.symm ▸ hmargin x ⟨hxm1, hnxm2⟩
        ⟨by linarith, by linarith [min_le_right (p.2 - p.1) (2 * thetaMin θ)]⟩)

lemma preTypeIter_nested (m : ℕ) :
    (preTypeIter a t θ m \ preTypeIter a t θ (m + 1) =
      ⋃ r ∈ redIntervals a t θ m, Icc r.1 r.2) ∧
    (∀ r ∈ redIntervals a t θ m,
      r.1 ≤ r.2 ∧ (∃ c ∈ preTypeIterIntervals a t θ m, c.1 < r.1 ∧ r.2 < c.2) ∧
      (∃ q₁ ∈ preTypeIterIntervals a t θ (m + 1), q₁.2 = r.1) ∧
      (∃ q₂ ∈ preTypeIterIntervals a t θ (m + 1), q₂.1 = r.2)) ∧
    (∀ p ∈ preTypeIterIntervals a t θ m,
      (∃ q ∈ preTypeIterIntervals a t θ (m + 1), q.1 = p.1) ∧
      (∃ q ∈ preTypeIterIntervals a t θ (m + 1), q.2 = p.2)) ∧
    (∀ q ∈ preTypeIterIntervals a t θ (m + 1),
      ((∃ c ∈ preTypeIterIntervals a t θ m, c.1 = q.1) ∨
        (∃ r ∈ redIntervals a t θ m, r.2 = q.1)) ∧
      ((∃ c ∈ preTypeIterIntervals a t θ m, c.2 = q.2) ∨
        (∃ r ∈ redIntervals a t θ m, r.1 = q.2))) := by
  obtain ⟨h1, _, hu1⟩ := preTypeIterIntervals_props hL ha0 ha1 t hθ m
  obtain ⟨h2, _, hu2⟩ := preTypeIterIntervals_props hL ha0 ha1 t hθ (m + 1)
  have hend : ∀ p ∈ preTypeIterIntervals a t θ m, ∃ δ > 0,
      Ioo p.1 (p.1 + δ) ⊆ openUnion (preTypeIterIntervals a t θ (m + 1)) ∧
      Ioo (p.2 - δ) p.2 ⊆ openUnion (preTypeIterIntervals a t θ (m + 1)) :=
    fun p hp ↦ by rw [hu2]; exact preTypeIter_endpoint_preservation hL ha0 ha1 t hθ m p hp
  have hr := nested_openUnion_red h2 hend
  have he := nested_openUnion_endpoints h1 h2
    (by rw [hu2, hu1]; exact preTypeIter_succ_subset hL ha0 ha1 t hθ m) hend
  rw [redIntervals, ← hu1]
  exact ⟨by rw [← hu2]; exact hr.1, hr.2, he.1, he.2⟩

/-- Lemma `\label{z74}`: `V_m \ V_{m+1}` is the union of the pairwise disjoint closed red
intervals in `redIntervals a t θ m`, each strictly inside a component of `V_m`. -/
theorem preTypeIter_sdiff_eq_biUnion_redIntervals (m : ℕ) :
    preTypeIter a t θ m \ preTypeIter a t θ (m + 1) =
      ⋃ r ∈ redIntervals a t θ m, Icc r.1 r.2 :=
  (preTypeIter_nested hL ha0 ha1 t hθ m).1

/-- Claim `\label{z51}`: red intervals are strictly ordered within each level and pairwise
disjoint across distinct levels. -/
theorem redIntervals_pairwise_disjoint :
    (∀ m : ℕ, (redIntervals a t θ m).Pairwise fun r₁ r₂ ↦ r₁.2 < r₂.1) ∧
    (∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ → ∀ r₁ ∈ redIntervals a t θ m₁, ∀ r₂ ∈ redIntervals a t θ m₂,
      Disjoint (Icc r₁.1 r₁.2) (Icc r₂.1 r₂.2)) := by
  refine ⟨fun m ↦ pairwise_redIntervalsAux (preTypeIterIntervals_props hL ha0 ha1 t hθ (m + 1)).1,
    fun {m₁ m₂} hne r₁ hr₁ r₂ hr₂ ↦ Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_⟩
  have h1 : x ∈ preTypeIter a t θ m₁ \ preTypeIter a t θ (m₁ + 1) :=
    (preTypeIter_sdiff_eq_biUnion_redIntervals hL ha0 ha1 t hθ m₁).symm ▸
      mem_iUnion₂.mpr ⟨r₁, hr₁, hx1⟩
  have h2 : x ∈ preTypeIter a t θ m₂ \ preTypeIter a t θ (m₂ + 1) :=
    (preTypeIter_sdiff_eq_biUnion_redIntervals hL ha0 ha1 t hθ m₂).symm ▸
      mem_iUnion₂.mpr ⟨r₂, hr₂, hx2⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact h1.2 (preTypeIter_antitone hL ha0 ha1 t hθ hlt h2.1)
  · exact h2.2 (preTypeIter_antitone hL ha0 ha1 t hθ hgt h1.1)

/-- Remark `\label{z48}`: every `x ∈ V_{m+1} \ V_{m+2}` lies in `[a * u + d_k, a * v + c_k]`
for some level-`(m + 1)` red interval `[u, v]` and stripe `S_k`. -/
theorem mem_sdiff_preTypeIter_shrunk (m : ℕ) {x : ℝ}
    (hx : x ∈ preTypeIter a t θ (m + 1) \ preTypeIter a t θ (m + 2)) :
    ∃ r ∈ redIntervals a t θ m, ∃ k : Fin (rifsStripeCount t θ),
      a * r.1 + stripeRight t θ k ≤ x ∧ x ≤ a * r.2 + stripeLeft t θ k := by
  obtain ⟨r, hr, s, hs, h1, h2⟩ := sdiff_shrunk_of_red_decomp hL ha0 ha1 t hθ
    (preTypeIter_sdiff_eq_biUnion_redIntervals hL ha0 ha1 t hθ m)
    (fun r hr ↦ (preTypeIter_nested hL ha0 ha1 t hθ m).2.1 r hr |>.2) hx
  rcases List.getElem_of_mem hs with ⟨k, hk, rfl⟩; exact ⟨r, hr, ⟨k, hk⟩, h1, h2⟩

/-- Length-shrinking bound: every level-`(m + 2)` red interval has length at most
`a * (v - u) - 2 * thetaMin θ` for some level-`(m + 1)` red interval `[u, v]`. -/
theorem redInterval_length_shrink (m : ℕ) {r' : ℝ × ℝ} (hr' : r' ∈ redIntervals a t θ (m + 1)) :
    ∃ r ∈ redIntervals a t θ m, r'.2 - r'.1 ≤ a * (r.2 - r.1) - 2 * thetaMin θ := by
  obtain ⟨hr'_le, _, _, _⟩ := (preTypeIter_nested hL ha0 ha1 t hθ (m + 1)).2.1 r' hr'
  have hr'_sub : Icc r'.1 r'.2 ⊆ preTypeIter a t θ (m + 1) \ preTypeIter a t θ (m + 2) := by
    rw [preTypeIter_sdiff_eq_biUnion_redIntervals hL ha0 ha1 t hθ (m + 1)]
    exact fun _ hx ↦ mem_iUnion₂.mpr ⟨r', hr', hx⟩
  obtain ⟨r, hr, k, hk1, hk2⟩ :=
    mem_sdiff_preTypeIter_shrunk hL ha0 ha1 t hθ m (hr'_sub ⟨le_rfl, hr'_le⟩)
  obtain ⟨_, _, _, ⟨q₂, hq₂, hq₂_eq⟩⟩ := (preTypeIter_nested hL ha0 ha1 t hθ m).2.1 r hr
  obtain ⟨hdm1, _, hum1⟩ := preTypeIterIntervals_props hL ha0 ha1 t hθ (m + 1)
  have hr'2_le : r'.2 ≤ a * r.2 + stripeLeft t θ k := by
    by_contra hlt; push Not at hlt
    have hq₂_lt : r.2 < q₂.2 := hq₂_eq ▸ hdm1.1 q₂ hq₂
    have hlt_b : a * r.2 + stripeLeft t θ k < min r'.2 (a * q₂.2 + stripeRight t θ k) :=
      lt_min hlt (by nlinarith [stripeLeft_lt_stripeRight t θ k])
    have hz_not : (a * r.2 + stripeLeft t θ k + min r'.2 (a * q₂.2 + stripeRight t θ k)) / 2 ∉
        preTypeIter a t θ (m + 2) := (hr'_sub ⟨by linarith,
      by linarith [min_le_left r'.2 (a * q₂.2 + stripeRight t θ k)]⟩).2
    exact hz_not (Ioo_affine_subset_preTypeIter_succ ha0 t θ hq₂_lt
      (hum1 ▸ hq₂_eq ▸ fun _ hz ↦ mem_iUnion₂.mpr ⟨q₂, hq₂, hz⟩) (List.getElem_mem k.isLt)
      ⟨by change a * r.2 + stripeLeft t θ k < _; linarith,
       by change _ < a * q₂.2 + stripeRight t θ k
          linarith [min_le_right r'.2 (a * q₂.2 + stripeRight t θ k)]⟩)
  exact ⟨r, hr, by linarith [two_mul_thetaMin_le_stripe_width t θ k]⟩

/-- Claim `\label{z15}`: the iterates `V_m` stabilize in finitely many steps. -/
theorem exists_preTypeIter_stabilizes :
    ∃ m : ℕ, preTypeIter a t θ m \ preTypeIter a t θ (m + 1) = ∅ := by
  by_contra hne_all; push Not at hne_all; have hθmin := thetaMin_pos hL hθ
  have hbound : ∀ m : ℕ, ∀ r ∈ redIntervals a t θ m,
      r.2 - r.1 ≤ (tildeBeta a t θ - tildeAlpha a t θ) - (m : ℝ) * (2 * thetaMin θ) := by
    intro m; induction m with
    | zero =>
      intro r hr; obtain ⟨_, ⟨c, hc, hc1, hc2⟩, _, _⟩ :=
        (preTypeIter_nested hL ha0 ha1 t hθ 0).2.1 r hr
      simp only [preTypeIterIntervals, List.mem_singleton] at hc; subst hc; simp; linarith
    | succ m ih =>
      intro r' hr'; obtain ⟨r, hr, hs⟩ := redInterval_length_shrink hL ha0 ha1 t hθ m hr'
      have : a * (r.2 - r.1) ≤ r.2 - r.1 := by
        nlinarith [(preTypeIter_nested hL ha0 ha1 t hθ m).2.1 r hr |>.1]
      have := ih r hr; push_cast; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((tildeBeta a t θ - tildeAlpha a t θ) / (2 * thetaMin θ))
  have hne := hne_all m; rw [preTypeIter_sdiff_eq_biUnion_redIntervals hL ha0 ha1 t hθ m] at hne
  rcases hne with ⟨x, hx⟩; simp only [mem_iUnion, mem_Icc] at hx; rcases hx with ⟨r, hr, h1, h2⟩
  linarith [hbound m r hr, (div_lt_iff₀ (by linarith)).mp hm]

theorem preTypeIter_stabilizationTime_sdiff :
    preTypeIter a t θ (stabilizationTime a t θ) \
      preTypeIter a t θ (stabilizationTime a t θ + 1) = ∅ := by
  have hex := exists_preTypeIter_stabilizes hL ha0 ha1 t hθ
  have hst : stabilizationTime a t θ = Nat.find hex := by unfold stabilizationTime; split_ifs; rfl
  rw [hst]; exact Nat.find_spec hex

/-- Fixed-point property `\Psi(T(0)) = T(0)`. -/
theorem rifsPsi_preTypeSpace : rifsPsi a t θ (preTypeSpace a t θ) = preTypeSpace a t θ := by
  rw [preTypeSpace, ← preTypeIter_succ]
  have hsdiff := preTypeIter_stabilizationTime_sdiff hL ha0 ha1 t hθ
  refine Subset.antisymm (preTypeIter_succ_subset hL ha0 ha1 t hθ _) fun x hx ↦ ?_
  by_contra hnot
  have hmem : x ∈ preTypeIter a t θ (stabilizationTime a t θ) \
      preTypeIter a t θ (stabilizationTime a t θ + 1) := ⟨hx, hnot⟩
  rw [hsdiff] at hmem; exact hmem

theorem preTypeIter_eq_preTypeSpace_of_ge {m : ℕ} (hm : stabilizationTime a t θ ≤ m) :
    preTypeIter a t θ m = preTypeSpace a t θ := by
  induction hm with
  | refl => rfl
  | step _ ih => rw [preTypeIter_succ, ih, rifsPsi_preTypeSpace hL ha0 ha1 t hθ]

theorem isOpen_preTypeSpace : IsOpen (preTypeSpace a t θ) := by
  rw [← rifsPsi_preTypeSpace hL ha0 ha1 t hθ]; exact isOpen_rifsPsi a t θ _

theorem preTypeSpace_subset_Ioo_tilde :
    preTypeSpace a t θ ⊆ Ioo (tildeAlpha a t θ) (tildeBeta a t θ) :=
  preTypeIter_antitone hL ha0 ha1 t hθ (Nat.zero_le _)

theorem preTypeSpace_nonempty : (preTypeSpace a t θ).Nonempty := by
  obtain ⟨hd, hne, hu⟩ := preTypeIterIntervals_props hL ha0 ha1 t hθ (stabilizationTime a t θ)
  rcases List.exists_mem_of_ne_nil _ hne with ⟨p, hp⟩; have := hd.1 p hp
  refine ⟨(p.1 + p.2) / 2, ?_⟩
  rw [preTypeSpace, ← hu]; exact mem_iUnion₂.mpr ⟨p, hp, by linarith, by linarith⟩

/-- Fact `\label{y70}`: forward invariance of `T(0)` under every affine support map
`y ↦ (a * y + t_i - θ_i, a * y + t_i + θ_i)`. -/
theorem Ioo_subset_preTypeSpace_of_mem {y : ℝ} (hy : y ∈ preTypeSpace a t θ) (i : Fin L) :
    Ioo (a * y + t i - θ i) (a * y + t i + θ i) ⊆ preTypeSpace a t θ := by
  rw [← rifsPsi_preTypeSpace hL ha0 ha1 t hθ]
  exact fun _ hx ↦ mem_iUnion₂.mpr ⟨y, hy, mem_iUnion.mpr ⟨i, hx⟩⟩

end PreTypeTheory


end

end Papers.arxiv_2305_00246
