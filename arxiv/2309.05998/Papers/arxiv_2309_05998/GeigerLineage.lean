module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Lukas Igelbrink, Jasper Ischebeck,
   "Ancestral reproductive bias in continuous time branching trees under various sampling
   schemes", arXiv:2309.05998, https://arxiv.org/abs/2309.05998, DOI:
   https://doi.org/10.1007/s00285-024-02105-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2309_05998.LeftmostMaxMarkers
public import Papers.arxiv_2309_05998.UniformAncestral

import PaperLib.Probability.BranchingProcess.BellmanHarrisMarkov
import TauCeti.Probability.Independence.InfinitePi

/-!
# Ancestral Marker Sequences and Leftmost Lexicographic Selection

Formalizes the ancestral marker sequences `bhAncestralMarkers`, the leftmost surviving individual
selection `bhGeigerPicked`, and the left-sibling count `bhGeigerLeftSiblings` along with their
measurability, lexicographic minimality, and root-branching `cons` decompositions for Section 6
(`\label{SecGeiger}`, Theorem 6.1 `\label{th:2-general}` / `\eqref{fullformula2}`) of Jan Lukas
Igelbrink and Jasper Ischebeck, *Ancestral reproductive bias in continuous-time branching trees
under various sampling schemes* (`arXiv:2309.05998`,
`II.tex:336-355`).

## Main declarations

- `Papers.arxiv_2309_05998.bhAncestralMarkers`: ancestral marker sequence along a tree node
  `u`.
- `Papers.arxiv_2309_05998.bhGeigerPicked`: individual `V ∈ bhAliveFinset ω.1 T` minimizing
  `bhAncestralMarkers ω.2 V` in lexicographic order `List.Lex (· < ·)` (tie-broken via
  `Encodable.encode V`, returning `[]` when empty).
- `Papers.arxiv_2309_05998.bhGeigerLeftSiblings`: count `K_i` of siblings at reproduction event
  `i` along `V = bhGeigerPicked T ω` with strictly smaller marker than `V.take (i + 1)`.
- `Papers.arxiv_2309_05998.bhGeigerPicked_cons`,
  `Papers.arxiv_2309_05998.bhGeigerLeftSiblings_cons`: root-branching recursive decompositions
  used in `Papers/arxiv_2309_05998/GeigerSampling.lean`.

## Source correspondence

- `II.tex`: Section 6 (`\label{SecGeiger}`, `II.tex:336-343`).

## Formalization Notes

None (see `Papers/arxiv_2309_05998/GeigerSampling.lean` for Theorem 6.1 `k_i = 0` and renewal
boundary notes).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2309_05998

open ProbabilityTheory TauCeti.Probability

/-! ### 1. Ancestral marker sequences and lexicographic tie-breaking selection -/

section AncestralMarkersAndSelection

/-- Sequence of markers `(m [u_0], m [u_0, u_1], ..., m u)` along nonempty prefixes of `u`. -/
@[expose] def bhAncestralMarkers (m : List ℕ → ℝ) (u : List ℕ) : List ℝ :=
  (List.range u.length).map fun i ↦ m (u.take (i + 1))

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bhAncestralMarkers`. -/
theorem bhAncestralMarkers_def (m : List ℕ → ℝ) (u : List ℕ) :
    bhAncestralMarkers m u = (List.range u.length).map fun i ↦ m (u.take (i + 1)) := rfl

@[simp, grind =]
theorem bhAncestralMarkers_nil (m : List ℕ → ℝ) : bhAncestralMarkers m [] = [] := rfl

@[simp, grind =]
theorem bhAncestralMarkers_cons (m : List ℕ → ℝ) (c : ℕ) (u : List ℕ) :
    bhAncestralMarkers m (c :: u) = m [c] :: bhAncestralMarkers (fun v ↦ m (c :: v)) u := by
  simp only [bhAncestralMarkers_def, List.length_cons, List.range_succ_eq_map, List.map_cons,
    List.take_zero, List.take_succ_cons, List.map_map]; rfl

@[simp, grind =]
theorem length_bhAncestralMarkers (m : List ℕ → ℝ) (u : List ℕ) :
    (bhAncestralMarkers m u).length = u.length := by simp [bhAncestralMarkers_def]

private lemma bhAncestralMarkers_eraseRoot (m : List ℕ → ℝ) (u : List ℕ) :
    bhAncestralMarkers (fun w ↦ if w = [] then 0 else m w) u = bhAncestralMarkers m u := by
  simp only [bhAncestralMarkers_def, List.map_inj_left, List.mem_range]; intro i hi
  have hne : u.take (i + 1) ≠ [] := fun h ↦ by
    have hl := congrArg List.length h
    rw [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hi)] at hl; simp at hl
  simp [hne]

private lemma bhAncestralMarkers_injOn {m : List ℕ → ℝ} (hinj : Set.InjOn m {w | w ≠ []}) :
    Function.Injective (bhAncestralMarkers m) := by
  intro u; induction u generalizing m with
  | nil =>
    intro v hv
    exact (List.eq_nil_of_length_eq_zero (by simpa using congrArg List.length hv.symm)).symm
  | cons c u ih =>
    intro v hv; cases v with
    | nil => simp at hv
    | cons d v =>
      simp only [bhAncestralMarkers_cons, List.cons.injEq] at hv
      obtain ⟨rfl⟩ := List.singleton_inj.mp (hinj (by simp) (by simp) hv.1)
      rw [ih (fun _ _ _ _ h ↦ (List.cons_inj_right c).mp (hinj (by simp) (by simp) h)) hv.2]

private lemma list_lex_cons_iff {α : Type*} {r : α → α → Prop} {a b : α} {xs ys : List α} :
    List.Lex r (a :: xs) (b :: ys) ↔ r a b ∨ (a = b ∧ List.Lex r xs ys) :=
  ⟨fun h ↦ by cases h with | rel hl => exact Or.inl hl | cons hr => exact Or.inr ⟨rfl, hr⟩,
   fun h ↦ h.elim .rel fun ⟨e, hr⟩ ↦ e ▸ .cons hr⟩

private lemma list_lex_irrefl : ∀ (xs : List ℝ), ¬ List.Lex (· < ·) xs xs
  | [], h => nomatch h
  | _ :: _, .rel h => lt_irrefl _ h
  | _ :: xs, .cons h => list_lex_irrefl xs h

private lemma list_lex_trans : ∀ {xs ys zs : List ℝ},
    List.Lex (· < ·) xs ys → List.Lex (· < ·) ys zs → List.Lex (· < ·) xs zs
  | [], _ :: _, _ :: _, .nil, _ => .nil
  | _ :: _, _ :: _, _ :: _, .rel h1, .rel h2 => .rel (lt_trans h1 h2)
  | _ :: _, _ :: _, _ :: _, .rel h1, .cons _ => .rel h1
  | _ :: _, _ :: _, _ :: _, .cons _, .rel h2 => .rel h2
  | _ :: _, _ :: _, _ :: _, .cons h1, .cons h2 => .cons (list_lex_trans h1 h2)

private lemma list_lex_trichotomous :
    ∀ (xs ys : List ℝ), List.Lex (· < ·) xs ys ∨ xs = ys ∨ List.Lex (· < ·) ys xs
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl .nil
  | _ :: _, [] => Or.inr (Or.inr .nil)
  | a :: xs, b :: ys => by
    rcases lt_trichotomy a b with h | rfl | h
    · exact Or.inl (.rel h)
    · rcases list_lex_trichotomous xs ys with h1 | rfl | h2
      exacts [Or.inl (.cons h1), Or.inr (Or.inl rfl), Or.inr (Or.inr (.cons h2))]
    · exact Or.inr (Or.inr (.rel h))

private def lexMarkerLt (m : List ℕ → ℝ) (u v : List ℕ) : Prop :=
  List.Lex (· < ·) (bhAncestralMarkers m u) (bhAncestralMarkers m v) ∨
    (bhAncestralMarkers m u = bhAncestralMarkers m v ∧ Encodable.encode u < Encodable.encode v)

private lemma lexMarkerLt_irrefl (m : List ℕ → ℝ) (u : List ℕ) : ¬ lexMarkerLt m u u
  | Or.inl h => list_lex_irrefl _ h
  | Or.inr ⟨_, h⟩ => lt_irrefl _ h

private lemma lexMarkerLt_trans {m : List ℕ → ℝ} {u v w : List ℕ}
    (huv : lexMarkerLt m u v) (hvw : lexMarkerLt m v w) : lexMarkerLt m u w := by
  rcases huv with h1 | ⟨e1, c1⟩ <;> rcases hvw with h2 | ⟨e2, c2⟩
  exacts [Or.inl (list_lex_trans h1 h2), Or.inl (e2 ▸ h1), Or.inl (e1 ▸ h2),
    Or.inr ⟨e1.trans e2, lt_trans c1 c2⟩]

private lemma lexMarkerLt_trichotomous (m : List ℕ → ℝ) (u v : List ℕ) :
    lexMarkerLt m u v ∨ u = v ∨ lexMarkerLt m v u := by
  rcases list_lex_trichotomous (bhAncestralMarkers m u) (bhAncestralMarkers m v) with h | e | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (Encodable.encode u) (Encodable.encode v) with c | c | c
    exacts [Or.inl (Or.inr ⟨e, c⟩), Or.inr (Or.inl (Encodable.encode_injective c)),
      Or.inr (Or.inr (Or.inr ⟨e.symm, c⟩))]
  · exact Or.inr (Or.inr (Or.inl h))

private lemma exists_lexMarkerMin {s : Finset (List ℕ)} (hs : s.Nonempty) (m : List ℕ → ℝ) :
    ∃ u ∈ s, ∀ v ∈ s, v ≠ u → lexMarkerLt m u v := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    by_cases hs' : s.Nonempty
    · obtain ⟨u, hu, hmin⟩ := ih hs'
      rcases lexMarkerLt_trichotomous m a u with hlt | rfl | hgt
      · refine ⟨a, Finset.mem_insert_self a s, fun v hv hne ↦ ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact (hne rfl).elim
        · exact if hvu : v = u then hvu ▸ hlt else lexMarkerLt_trans hlt (hmin v hvs hvu)
      · exact (ha hu).elim
      · refine ⟨u, Finset.mem_insert_of_mem hu, fun v hv hne ↦ ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvs
        exacts [hgt, hmin v hvs hne]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'; subst hs'
      exact ⟨a, Finset.mem_singleton_self a, fun v hv hne ↦
        (hne (Finset.mem_singleton.mp hv)).elim⟩

private def finsetLexMin {s : Finset (List ℕ)} (hs : s.Nonempty) (m : List ℕ → ℝ) : List ℕ :=
  Classical.choose (exists_lexMarkerMin hs m)

private lemma finsetLexMin_eq_iff {s : Finset (List ℕ)} (hs : s.Nonempty) (m : List ℕ → ℝ)
    {u₀ : List ℕ} :
    finsetLexMin hs m = u₀ ↔ u₀ ∈ s ∧ ∀ v ∈ s, v ≠ u₀ → lexMarkerLt m u₀ v := by
  obtain ⟨hmem, hmin⟩ := Classical.choose_spec (exists_lexMarkerMin hs m)
  refine ⟨by rintro rfl; exact ⟨hmem, hmin⟩, fun ⟨hu₀, hlt⟩ ↦ ?_⟩
  by_contra hne
  exact lexMarkerLt_irrefl m _ (lexMarkerLt_trans (hmin u₀ hu₀ (Ne.symm hne)) (hlt _ hmem hne))

private lemma finsetLexMin_mem {s : Finset (List ℕ)} (hs : s.Nonempty) (m : List ℕ → ℝ) :
    finsetLexMin hs m ∈ s := ((finsetLexMin_eq_iff hs m).mp rfl).1

private lemma encode_cons_lt_encode_cons (c : ℕ) {v₁ v₂ : List ℕ}
    (hv : Encodable.encode v₁ < Encodable.encode v₂) :
    Encodable.encode (c :: v₁) < Encodable.encode (c :: v₂) := by
  simp only [Encodable.encode_list_cons, Nat.pair]; split_ifs <;> nlinarith

private lemma measurableSet_ancestralMarkers_eq (u v : List ℕ) :
    MeasurableSet {p : (List ℕ → ℝ) × (List ℕ → ℝ) |
      bhAncestralMarkers p.1 u = bhAncestralMarkers p.2 v} := by
  induction u generalizing v with
  | nil => cases v <;> simp
  | cons c u ih =>
    cases v with
    | nil => simp
    | cons d v =>
      rw [show {p : (List ℕ → ℝ) × (List ℕ → ℝ) |
            bhAncestralMarkers p.1 (c :: u) = bhAncestralMarkers p.2 (d :: v)} =
          {p | p.1 [c] = p.2 [d]} ∩ (fun p : (List ℕ → ℝ) × (List ℕ → ℝ) ↦
            (fun w ↦ p.1 (c :: w), fun w ↦ p.2 (d :: w))) ⁻¹'
            {q | bhAncestralMarkers q.1 u = bhAncestralMarkers q.2 v} from by
        ext p; simp [bhAncestralMarkers_cons]]
      exact (measurableSet_eq_fun ((measurable_pi_apply [c]).comp measurable_fst)
        ((measurable_pi_apply [d]).comp measurable_snd)).inter ((ih v).preimage
          ((measurable_pi_iff.mpr fun w ↦
              (measurable_pi_apply (c :: w)).comp measurable_fst).prodMk
            (measurable_pi_iff.mpr fun w ↦ (measurable_pi_apply (d :: w)).comp measurable_snd)))

private lemma measurableSet_ancestralMarkers_lex (u v : List ℕ) :
    MeasurableSet {p : (List ℕ → ℝ) × (List ℕ → ℝ) |
      List.Lex (· < ·) (bhAncestralMarkers p.1 u) (bhAncestralMarkers p.2 v)} := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [bhAncestralMarkers_nil]
    | cons d v =>
      rw [show {p : (List ℕ → ℝ) × (List ℕ → ℝ) | List.Lex (· < ·) (bhAncestralMarkers p.1 [])
            (bhAncestralMarkers p.2 (d :: v))} = Set.univ from by ext p; simp]
      exact MeasurableSet.univ
  | cons c u ih =>
    cases v with
    | nil =>
      rw [show {p : (List ℕ → ℝ) × (List ℕ → ℝ) | List.Lex (· < ·)
            (bhAncestralMarkers p.1 (c :: u)) (bhAncestralMarkers p.2 [])} = ∅ from by ext p; simp]
      exact MeasurableSet.empty
    | cons d v =>
      rw [show {p : (List ℕ → ℝ) × (List ℕ → ℝ) |
            List.Lex (· < ·) (bhAncestralMarkers p.1 (c :: u))
              (bhAncestralMarkers p.2 (d :: v))} =
          {p | p.1 [c] < p.2 [d]} ∪ ({p | p.1 [c] = p.2 [d]} ∩
            (fun p : (List ℕ → ℝ) × (List ℕ → ℝ) ↦
              (fun w ↦ p.1 (c :: w), fun w ↦ p.2 (d :: w))) ⁻¹'
              {q | List.Lex (· < ·) (bhAncestralMarkers q.1 u) (bhAncestralMarkers q.2 v)}) from by
        ext p; simp [bhAncestralMarkers_cons, list_lex_cons_iff]]
      have hm1 : Measurable fun p : (List ℕ → ℝ) × (List ℕ → ℝ) ↦ p.1 [c] :=
        (measurable_pi_apply [c]).comp measurable_fst
      have hm2 : Measurable fun p : (List ℕ → ℝ) × (List ℕ → ℝ) ↦ p.2 [d] :=
        (measurable_pi_apply [d]).comp measurable_snd
      exact (measurableSet_lt hm1 hm2).union
        ((measurableSet_eq_fun hm1 hm2).inter ((ih v).preimage
          ((measurable_pi_iff.mpr fun w ↦
              (measurable_pi_apply (c :: w)).comp measurable_fst).prodMk
            (measurable_pi_iff.mpr fun w ↦
              (measurable_pi_apply (d :: w)).comp measurable_snd))))

private lemma measurableSet_lexMarkerLt (u v : List ℕ) :
    MeasurableSet {m : List ℕ → ℝ | lexMarkerLt m u v} := by
  have hdiag : Measurable fun m : List ℕ → ℝ ↦ (m, m) := measurable_id.prodMk measurable_id
  have henc : MeasurableSet {m : List ℕ → ℝ | Encodable.encode u < Encodable.encode v} :=
    if h : Encodable.encode u < Encodable.encode v then by simp [h] else by simp [h]
  exact ((measurableSet_ancestralMarkers_lex u v).preimage hdiag).union
    (((measurableSet_ancestralMarkers_eq u v).preimage hdiag).inter henc)

private lemma measurableSet_finsetLexMin_eq {s : Finset (List ℕ)} (hs : s.Nonempty)
    (u₀ : List ℕ) : MeasurableSet {m : List ℕ → ℝ | finsetLexMin hs m = u₀} := by
  by_cases hu₀ : u₀ ∈ s
  · rw [show {m : List ℕ → ℝ | finsetLexMin hs m = u₀} =
        ⋂ v ∈ s.erase u₀, {m : List ℕ → ℝ | lexMarkerLt m u₀ v} from by
      ext m; simp only [finsetLexMin_eq_iff, hu₀, true_and, Set.mem_ofPred_eq, Set.mem_iInter,
        Finset.mem_erase]
      exact ⟨fun h v hv ↦ h v hv.2 hv.1, fun h v hv hne ↦ h v ⟨hne, hv⟩⟩]
    exact Finset.measurableSet_biInter _ fun v _ ↦ measurableSet_lexMarkerLt u₀ v
  · rw [show {m : List ℕ → ℝ | finsetLexMin hs m = u₀} = ∅ from by
      ext m; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun heq ↦ hu₀ (heq ▸ finsetLexMin_mem hs m)]; exact MeasurableSet.empty

private lemma bhAliveFinset_eq_empty_of_not_lt_top' {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0}
    (hinf : ¬ bhPopCount ω t < ⊤) : bhAliveFinset ω t = ∅ :=
  dite_eq_right fun hf ↦ ((bhPopCount_lt_top_iff_finite ω t).mpr hf).not_ge (not_lt.mp hinf)

private lemma bhPopCount_lt_top_of_zero_lt_bhPopSize' {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0}
    (hpos : 0 < bhPopSize ω t) : bhPopCount ω t < ⊤ := by
  by_contra hnot; have htop : bhPopCount ω t = ⊤ := top_le_iff.mp (not_lt.mp hnot)
  rw [bhPopSize_def, htop, ENNReal.toReal_top, Nat.floor_zero] at hpos; exact hpos.false

private lemma bhAliveFinset_nonempty_of_pos' {ω : List ℕ → ℕ × ℝ≥0} {t : ℝ≥0}
    (hpos : 0 < bhPopSize ω t) : (bhAliveFinset ω t).Nonempty := by
  rw [← Finset.card_pos, card_bhAliveFinset_eq_bhPopSize
    (bhPopCount_lt_top_of_zero_lt_bhPopSize' hpos)]; exact hpos

private lemma measurableSet_bhAliveFinset_apply_eq {α : Type*} [MeasurableSpace α]
    {f : α → List ℕ → ℕ × ℝ≥0} (hf : Measurable f) {g : α → ℝ≥0} (hg : Measurable g)
    (s : Finset (List ℕ)) : MeasurableSet {x : α | bhAliveFinset (f x) (g x) = s} := by
  let matchSet : Set α := {x | bhPopCount (f x) (g x) < ⊤} ∩ ⋂ u : List ℕ,
    if u ∈ s then {x | u ∈ bhAliveAtSet (f x) (g x)} else {x | u ∈ bhAliveAtSet (f x) (g x)}ᶜ
  have hm_m : MeasurableSet matchSet :=
    ((measurable_uncurry_bhPopCount.comp (hf.prodMk hg)) measurableSet_Iio).inter
      (MeasurableSet.iInter fun u ↦ by
        have hum : MeasurableSet {x : α | u ∈ bhAliveAtSet (f x) (g x)} := by
          rw [show {x : α | u ∈ bhAliveAtSet (f x) (g x)} =
              {x | ulamHarrisAlive (bhOffspring (f x)) u = true} ∩
                ({x | bhBirthTime (f x) u ≤ g x} ∩ {x | g x < bhDeathTime (f x) u}) from by
            ext x; simp [mem_bhAliveAtSet_iff]]
          exact (((measurable_ulamHarrisAlive u).comp (measurable_bhOffspring.comp hf))
              (measurableSet_singleton true)).inter
            ((measurableSet_le ((measurable_bhBirthTime u).comp hf) hg).inter
              (measurableSet_lt hg ((measurable_bhDeathTime u).comp hf)))
        split_ifs <;> [exact hum; exact hum.compl])
  have hiff : ∀ x, x ∈ matchSet ↔ bhPopCount (f x) (g x) < ⊤ ∧ bhAliveFinset (f x) (g x) = s := by
    intro x; simp only [matchSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun ⟨hf', hu⟩ ↦ ⟨hf', Finset.ext fun u ↦ ?_⟩, fun ⟨hf', he⟩ ↦ ⟨hf', fun u ↦ ?_⟩⟩
    · rw [mem_bhAliveFinset hf']
      by_cases h : u ∈ s
      · exact iff_of_true (by have := hu u; rwa [ite_eq_left h] at this) h
      · exact iff_of_false (by have := hu u; rwa [ite_eq_right h] at this) h
    · by_cases h : u ∈ s
      · rw [ite_eq_left h]; exact (mem_bhAliveFinset hf').mp (he ▸ h)
      · rw [ite_eq_right h]; intro hm; exact h (he ▸ (mem_bhAliveFinset hf').mpr hm)
  by_cases hs : s = ∅
  · subst hs
    rw [show {x : α | bhAliveFinset (f x) (g x) = ∅} =
        {x | ¬ bhPopCount (f x) (g x) < ⊤} ∪ matchSet from by
      ext x; rw [Set.mem_union, hiff]
      exact ⟨fun h ↦ if hf' : bhPopCount (f x) (g x) < ⊤ then Or.inr ⟨hf', h⟩ else Or.inl hf',
        fun h ↦ h.elim bhAliveFinset_eq_empty_of_not_lt_top' And.right⟩]
    exact ((measurable_uncurry_bhPopCount.comp (hf.prodMk hg)) measurableSet_Iio).compl.union hm_m
  · rw [show {x : α | bhAliveFinset (f x) (g x) = s} = matchSet from by
      ext x; rw [hiff]
      exact ⟨fun h ↦ ⟨by by_contra hinf; exact hs (h.symm.trans
        (bhAliveFinset_eq_empty_of_not_lt_top' hinf)), h⟩, And.right⟩]; exact hm_m

/-- Individual `V` alive at `T` minimizing `bhAncestralMarkers ω.2 V` in lexicographic order
`List.Lex (· < ·)` on `bhAliveFinset ω.1 T` (tie-broken via `Encodable.encode V`). -/
@[expose] def bhGeigerPicked (T : ℝ≥0) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) : List ℕ :=
  if (bhAliveFinset ω.1 T).Nonempty then
    Classical.epsilon fun u ↦ u ∈ bhAliveFinset ω.1 T ∧
      ∀ v ∈ bhAliveFinset ω.1 T, v ≠ u →
        List.Lex (· < ·) (bhAncestralMarkers ω.2 u) (bhAncestralMarkers ω.2 v) ∨
          (bhAncestralMarkers ω.2 u = bhAncestralMarkers ω.2 v ∧
            Encodable.encode u < Encodable.encode v)
  else []

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bhGeigerPicked`. -/
theorem bhGeigerPicked_def (T : ℝ≥0) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) :
    bhGeigerPicked T ω =
      if (bhAliveFinset ω.1 T).Nonempty then
        Classical.epsilon fun u ↦ u ∈ bhAliveFinset ω.1 T ∧
          ∀ v ∈ bhAliveFinset ω.1 T, v ≠ u →
            List.Lex (· < ·) (bhAncestralMarkers ω.2 u) (bhAncestralMarkers ω.2 v) ∨
              (bhAncestralMarkers ω.2 u = bhAncestralMarkers ω.2 v ∧
                Encodable.encode u < Encodable.encode v)
      else [] := rfl

private lemma bhGeigerPicked_eq_finsetLexMin {T : ℝ≥0}
    {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)} (h : (bhAliveFinset ω.1 T).Nonempty) :
    bhGeigerPicked T ω = finsetLexMin h ω.2 := by
  rw [bhGeigerPicked_def, ite_eq_left h]
  have hex : ∃ u, u ∈ bhAliveFinset ω.1 T ∧ ∀ v ∈ bhAliveFinset ω.1 T, v ≠ u →
      lexMarkerLt ω.2 u v := ⟨finsetLexMin h ω.2, (finsetLexMin_eq_iff h ω.2).mp rfl⟩
  exact ((finsetLexMin_eq_iff h ω.2).mpr (Classical.epsilon_spec hex)).symm

/-- Measurability of `{x | bhGeigerPicked (g x) (f x, m x) = u}` for measurable `f`, `m`, `g`. -/
theorem measurableSet_bhGeigerPicked_apply_eq {α : Type*} [MeasurableSpace α]
    {f : α → List ℕ → ℕ × ℝ≥0} (hf : Measurable f) {m : α → List ℕ → ℝ} (hm : Measurable m)
    {g : α → ℝ≥0} (hg : Measurable g) (u : List ℕ) :
    MeasurableSet {x : α | bhGeigerPicked (g x) (f x, m x) = u} := by
  classical
  have huniv : MeasurableSet {x : α | ([] : List ℕ) = u} :=
    if h : ([] : List ℕ) = u then by simp [h] else by simp [h]
  rw [show {x : α | bhGeigerPicked (g x) (f x, m x) = u} =
      ({x | bhAliveFinset (f x) (g x) = ∅} ∩ {x | ([] : List ℕ) = u}) ∪
        ⋃ s : {s : Finset (List ℕ) // s.Nonempty},
          ({x | bhAliveFinset (f x) (g x) = s.1} ∩ {x | finsetLexMin s.2 (m x) = u}) from by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
      Subtype.exists]
    refine ⟨fun hu ↦ ?_, fun h ↦ h.elim (fun ⟨h0, hu⟩ ↦ by simp [bhGeigerPicked_def, h0, hu])
      (fun ⟨s, hs, hfs, hu⟩ ↦ ?_)⟩
    · by_cases hne : (bhAliveFinset (f x) (g x)).Nonempty
      · exact Or.inr ⟨_, hne, rfl, by rwa [bhGeigerPicked_eq_finsetLexMin hne] at hu⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact Or.inl ⟨hne, by simpa [bhGeigerPicked_def, hne] using hu⟩
    · have hne : (bhAliveFinset (f x) (g x)).Nonempty := hfs ▸ hs
      rw [bhGeigerPicked_eq_finsetLexMin hne]; subst s; exact hu]
  exact ((measurableSet_bhAliveFinset_apply_eq hf hg ∅).inter huniv).union
    (MeasurableSet.iUnion fun s ↦ (measurableSet_bhAliveFinset_apply_eq hf hg s.1).inter
      (hm (measurableSet_finsetLexMin_eq s.2 u)))

/-- Erasing the root marker does not change `Papers.arxiv_2309_05998.bhGeigerPicked`. -/
theorem bhGeigerPicked_eraseRoot (T : ℝ≥0) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) :
    bhGeigerPicked T (ω.1, fun w ↦ if w = [] then 0 else ω.2 w) = bhGeigerPicked T ω := by
  by_cases hne : (bhAliveFinset ω.1 T).Nonempty
  · rw [bhGeigerPicked_eq_finsetLexMin (ω := (ω.1, fun w ↦ if w = [] then 0 else ω.2 w)) hne,
      bhGeigerPicked_eq_finsetLexMin (ω := ω) hne, finsetLexMin_eq_iff]
    refine ⟨finsetLexMin_mem hne ω.2, fun v hv hne_v ↦ ?_⟩
    simpa only [lexMarkerLt, bhAncestralMarkers_eraseRoot] using
      ((finsetLexMin_eq_iff hne ω.2).mp rfl).2 v hv hne_v
  · simp [bhGeigerPicked_def, hne]

/-- Before the root's first reproduction time (`T < (ω.1 []).2`), the root `[]` is the sole alive
individual and `Papers.arxiv_2309_05998.bhGeigerPicked T ω = []`. -/
theorem bhGeigerPicked_eq_nil_of_lt_rootLifetime {T : ℝ≥0}
    {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)} (hlt : T < (ω.1 []).2) :
    bhGeigerPicked T ω = [] := by
  have hfin1 : bhPopCount ω.1 T < ⊤ := by
    rw [bhPopCount_of_lt_rootLifetime hlt]; exact ENNReal.one_lt_top
  have hempty : bhAliveFinset ω.1 T = {[]} := by
    ext u; rw [mem_bhAliveFinset hfin1, bhAliveAtSet_of_lt_rootLifetime hlt,
      Set.mem_singleton_iff, Finset.mem_singleton]
  have hne : (bhAliveFinset ω.1 T).Nonempty := ⟨[], by simp [hempty]⟩
  rw [bhGeigerPicked_eq_finsetLexMin hne, finsetLexMin_eq_iff]
  exact ⟨by simp [hempty], fun v hv hne_v ↦
    (hne_v (by rwa [hempty, Finset.mem_singleton] at hv)).elim⟩

/-- Whenever `0 < bhPopSize ω.1 T`, `bhGeigerPicked T ω ∈ bhAliveFinset ω.1 T`. -/
theorem bhGeigerPicked_mem_bhAliveFinset {T : ℝ≥0}
    {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)} (hpos : 0 < bhPopSize ω.1 T) :
    bhGeigerPicked T ω ∈ bhAliveFinset ω.1 T := by
  have hne := bhAliveFinset_nonempty_of_pos' hpos
  rw [bhGeigerPicked_eq_finsetLexMin hne]; exact finsetLexMin_mem hne ω.2

/-- When `0 < bhPopSize ω.1 T` and markers on nonempty nodes are distinct, `bhGeigerPicked T ω`
strictly precedes every other `v ∈ bhAliveFinset ω.1 T` in `List.Lex (· < ·)`. -/
theorem bhGeigerPicked_lex_min {T : ℝ≥0} {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)}
    (hpos : 0 < bhPopSize ω.1 T) (hinj : Set.InjOn ω.2 {v | v ≠ []})
    {v : List ℕ} (hv : v ∈ bhAliveFinset ω.1 T) (hne : v ≠ bhGeigerPicked T ω) :
    List.Lex (· < ·) (bhAncestralMarkers ω.2 (bhGeigerPicked T ω))
      (bhAncestralMarkers ω.2 v) := by
  have hne_s := bhAliveFinset_nonempty_of_pos' hpos
  have hmin : finsetLexMin hne_s ω.2 = bhGeigerPicked T ω :=
    (bhGeigerPicked_eq_finsetLexMin hne_s).symm
  rcases ((finsetLexMin_eq_iff hne_s ω.2).mp hmin).2 v hv hne with hlt | ⟨heq, _⟩
  · exact hlt
  · exact (hne ((bhAncestralMarkers_injOn hinj heq).symm)).elim

/-- Preimages of singletons under `Papers.arxiv_2309_05998.bhGeigerPicked T` are measurable. -/
theorem measurableSet_bhGeigerPicked_eq (T : ℝ≥0) (u : List ℕ) :
    MeasurableSet {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) | bhGeigerPicked T ω = u} :=
  measurableSet_bhGeigerPicked_apply_eq measurable_fst measurable_snd measurable_const u

/-- Measurability of `Papers.arxiv_2309_05998.bhGeigerPicked T`. -/
@[fun_prop]
theorem measurable_bhGeigerPicked (T : ℝ≥0) : Measurable (bhGeigerPicked T) :=
  measurable_to_countable' (measurableSet_bhGeigerPicked_eq T)

/-- Root-branching decomposition of `Papers.arxiv_2309_05998.bhGeigerPicked`. -/
theorem bhGeigerPicked_cons {T : ℝ≥0} {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)}
    (ht : (ω.1 []).2 ≤ T) (hpos : 0 < bhPopSize ω.1 T) (hfin : bhPopCount ω.1 T < ⊤)
    (hinj : Set.InjOn (fun c : ℕ ↦ ω.2 [c]) (Finset.range (ω.1 []).1)) :
    bhGeigerPicked T ω =
      let c₀ := geigerArgmin (ω.1 []).1 (fun c ω' ↦ ω'.2 [c])
        (bhRootChildPop (T - (ω.1 []).2)) ω
      c₀ :: bhGeigerPicked (T - (ω.1 []).2) (bhUnifShift [c₀] ω) := by
  dsimp only
  let t := T - (ω.1 []).2; let ℓ := (ω.1 []).1
  let U : ℕ → (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) → ℝ := fun c ω' ↦ ω'.2 [c]
  let N := bhRootChildPop t; let c₀ := geigerArgmin ℓ U N ω
  have hsum : 0 < ∑ c ∈ Finset.range ℓ, N c ω := by
    have hpop := bhPopSize_of_rootLifetime_le_of_lt_top ht hfin
    simpa [N, bhRootChildPop_def, t, ℓ] using hpop ▸ hpos
  have hc₀_lt : c₀ < ℓ := geigerArgmin_lt U N hsum
  have hN_c₀ : 0 < bhPopSize (bhUnifShift [c₀] ω).1 t := pos_apply_geigerArgmin U N hsum
  let v₀ := bhGeigerPicked t (bhUnifShift [c₀] ω)
  have hsub_fin : ∀ c ∈ Finset.range ℓ, bhPopCount (bhShift [c] ω.1) t < ⊤ := fun c hc ↦
    (Finset.single_le_sum (f := fun c ↦ bhPopCount (bhShift [c] ω.1) t) (fun _ _ ↦ zero_le)
      hc).trans_lt (by rw [(bhPopCount_of_rootLifetime_le ht).symm]; exact hfin)
  have hne_s := bhAliveFinset_nonempty_of_pos' hpos
  rw [bhGeigerPicked_eq_finsetLexMin hne_s, finsetLexMin_eq_iff]
  refine ⟨?_, fun w hw hne_w ↦ ?_⟩
  · rw [bhAliveFinset_of_rootLifetime_le ht hfin, Finset.mem_biUnion]
    exact ⟨c₀, Finset.mem_range.mpr hc₀_lt,
      Finset.mem_map.mpr ⟨v₀, bhGeigerPicked_mem_bhAliveFinset hN_c₀, rfl⟩⟩
  · rw [bhAliveFinset_of_rootLifetime_le ht hfin, Finset.mem_biUnion] at hw
    rcases hw with ⟨c, hc, hw'⟩
    rcases Finset.mem_map.mp hw' with ⟨v, hv, hvw⟩
    dsimp only [Function.Embedding.coeFn_mk] at hvw; subst w
    by_cases hcc₀ : c = c₀
    · subst c
      have hsub_ne := bhAliveFinset_nonempty_of_pos' hN_c₀
      have hv₀_min : finsetLexMin hsub_ne (bhUnifShift [c₀] ω).2 = v₀ :=
        (bhGeigerPicked_eq_finsetLexMin hsub_ne).symm
      rcases ((finsetLexMin_eq_iff hsub_ne (bhUnifShift [c₀] ω).2).mp hv₀_min).2 v hv
          (fun heq ↦ hne_w (by rw [heq])) with hlt | ⟨heq, henc⟩
      · exact Or.inl (by simp only [bhAncestralMarkers_cons]; exact .cons hlt)
      · refine Or.inr ⟨?_, encode_cons_lt_encode_cons c₀ henc⟩
        simp only [bhAncestralMarkers_cons]; exact congrArg (ω.2 [c₀] :: ·) heq
    · have hNc_pos : 0 < bhRootChildPop t c ω := by
        rw [bhRootChildPop_def, ← card_bhAliveFinset_eq_bhPopSize (hsub_fin c hc),
          Finset.card_pos]
        exact ⟨v, hv⟩
      have hU_lt : ω.2 [c₀] < ω.2 [c] :=
        ((geigerArgmin_eq_iff_of_injOn U N hinj hc₀_lt).mp rfl).2 c
          (Finset.mem_erase.mpr ⟨hcc₀, hc⟩) hNc_pos
      exact Or.inl (by simp only [bhAncestralMarkers_cons]; exact .rel hU_lt)

/-- Number `K_i` of siblings at reproduction event `i` along `V = bhGeigerPicked T ω` having
strictly smaller marker than `V.take (i + 1)`. -/
@[expose] def bhGeigerLeftSiblings (T : ℝ≥0)
    (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) (i : ℕ) : ℕ :=
  let V := bhGeigerPicked T ω
  ((Finset.range (ω.1 (V.take i)).1).filter fun c ↦
    ω.2 (V.take i ++ [c]) < ω.2 (V.take (i + 1))).card

/-- Definitional unfolding of `Papers.arxiv_2309_05998.bhGeigerLeftSiblings`. -/
theorem bhGeigerLeftSiblings_def (T : ℝ≥0) (ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)) (i : ℕ) :
    bhGeigerLeftSiblings T ω i =
      ((Finset.range (ω.1 ((bhGeigerPicked T ω).take i)).1).filter fun c ↦
        ω.2 ((bhGeigerPicked T ω).take i ++ [c]) <
          ω.2 ((bhGeigerPicked T ω).take (i + 1))).card := rfl

/-- Erasing the root marker does not change `Papers.arxiv_2309_05998.bhGeigerLeftSiblings`
below `(bhGeigerPicked T ω).length`. -/
theorem bhGeigerLeftSiblings_eraseRoot_of_lt (T : ℝ≥0)
    {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)} {i : ℕ} (hi : i < (bhGeigerPicked T ω).length) :
    bhGeigerLeftSiblings T (ω.1, fun w ↦ if w = [] then 0 else ω.2 w) i =
      bhGeigerLeftSiblings T ω i := by
  rw [bhGeigerLeftSiblings_def, bhGeigerLeftSiblings_def, bhGeigerPicked_eraseRoot]
  congr 1; refine Finset.filter_congr fun c _ ↦ ?_
  have h1 : (bhGeigerPicked T ω).take i ++ [c] ≠ [] := by simp
  have h2 : (bhGeigerPicked T ω).take (i + 1) ≠ [] := fun h ↦ by
    have hl := congrArg List.length h
    rw [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hi)] at hl; simp at hl
  simp [h1, h2]

private lemma measurable_card_filter_leftSiblings (u : List ℕ) (i n : ℕ) :
    Measurable fun ω₂ : List ℕ → ℝ ↦
      ((Finset.range n).filter fun c ↦ ω₂ (u.take i ++ [c]) < ω₂ (u.take (i + 1))).card := by
  rw [show (fun ω₂ : List ℕ → ℝ ↦
        ((Finset.range n).filter fun c ↦ ω₂ (u.take i ++ [c]) < ω₂ (u.take (i + 1))).card) =
      fun ω₂ ↦ ∑ c ∈ Finset.range n,
        if ω₂ (u.take i ++ [c]) < ω₂ (u.take (i + 1)) then 1 else 0 from
    funext fun ω₂ ↦ Finset.card_filter _ _]
  exact Finset.measurable_sum _ fun c _ ↦ Measurable.ite
    (measurableSet_lt (measurable_pi_apply (u.take i ++ [c]))
      (measurable_pi_apply (u.take (i + 1)))) measurable_const measurable_const

/-- Measurability of `Papers.arxiv_2309_05998.bhGeigerLeftSiblings T · i`. -/
@[fun_prop]
theorem measurable_bhGeigerLeftSiblings (T : ℝ≥0) (i : ℕ) :
    Measurable (fun ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) ↦ bhGeigerLeftSiblings T ω i) := by
  refine measurable_to_countable' fun m ↦ ?_
  change MeasurableSet {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) | bhGeigerLeftSiblings T ω i = m}
  rw [show {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) | bhGeigerLeftSiblings T ω i = m} =
      ⋃ (u : List ℕ) (ℓ : ℕ),
        ({ω | bhGeigerPicked T ω = u} ∩ {ω | (ω.1 (u.take i)).1 = ℓ}) ∩
          {ω | ((Finset.range ℓ).filter fun c ↦
            ω.2 (u.take i ++ [c]) < ω.2 (u.take (i + 1))).card = m} from by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      bhGeigerLeftSiblings_def]
    exact ⟨fun hm ↦ ⟨_, _, ⟨rfl, rfl⟩, hm⟩, fun ⟨_, _, ⟨rfl, rfl⟩, hm⟩ ↦ hm⟩]
  exact MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun ℓ ↦
    ((measurableSet_bhGeigerPicked_eq T u).inter
      ((measurable_fst.comp ((measurable_pi_apply (u.take i)).comp measurable_fst))
        (measurableSet_singleton ℓ))).inter
      (measurable_snd ((measurable_card_filter_leftSiblings u i ℓ) (measurableSet_singleton m)))

/-- Root-step value of `Papers.arxiv_2309_05998.bhGeigerLeftSiblings T ω 0`. -/
theorem bhGeigerLeftSiblings_cons_zero {T : ℝ≥0} {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)}
    (ht : (ω.1 []).2 ≤ T) (hpos : 0 < bhPopSize ω.1 T) (hfin : bhPopCount ω.1 T < ⊤)
    (hinj : Set.InjOn (fun c : ℕ ↦ ω.2 [c]) (Finset.range (ω.1 []).1)) :
    bhGeigerLeftSiblings T ω 0 =
      geigerLeftCount (ω.1 []).1 (fun c ω' ↦ ω'.2 [c])
        (bhRootChildPop (T - (ω.1 []).2)) ω := by
  have hsum : 0 < ∑ c ∈ Finset.range (ω.1 []).1, bhRootChildPop (T - (ω.1 []).2) c ω := by
    have hpop := bhPopSize_of_rootLifetime_le_of_lt_top ht hfin
    simpa [bhRootChildPop_def] using hpop ▸ hpos
  rw [bhGeigerLeftSiblings_def, bhGeigerPicked_cons ht hpos hfin hinj,
    geigerLeftCount_eq_card_filter_lt_geigerArgmin _ _ _ hsum]; simp

/-- Recursive step of `Papers.arxiv_2309_05998.bhGeigerLeftSiblings T ω (r + 1)`. -/
theorem bhGeigerLeftSiblings_cons_succ {T : ℝ≥0} {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)}
    (ht : (ω.1 []).2 ≤ T) (hpos : 0 < bhPopSize ω.1 T) (hfin : bhPopCount ω.1 T < ⊤)
    (hinj : Set.InjOn (fun c : ℕ ↦ ω.2 [c]) (Finset.range (ω.1 []).1)) (r : ℕ) :
    bhGeigerLeftSiblings T ω (r + 1) =
      let c₀ := geigerArgmin (ω.1 []).1 (fun c ω' ↦ ω'.2 [c])
        (bhRootChildPop (T - (ω.1 []).2)) ω
      bhGeigerLeftSiblings (T - (ω.1 []).2) (bhUnifShift [c₀] ω) r := by
  dsimp only; rw [bhGeigerLeftSiblings_def, bhGeigerLeftSiblings_def,
    bhGeigerPicked_cons ht hpos hfin hinj]; simp [bhUnifShift_def]; rfl

/-- Combined `Fin.cons` decomposition of `(bhGeigerLeftSiblings T ω i.1)_{i : Fin (j + 1)}`. -/
theorem bhGeigerLeftSiblings_cons {T : ℝ≥0} {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ)}
    (ht : (ω.1 []).2 ≤ T) (hpos : 0 < bhPopSize ω.1 T) (hfin : bhPopCount ω.1 T < ⊤)
    (hinj : Set.InjOn (fun c : ℕ ↦ ω.2 [c]) (Finset.range (ω.1 []).1)) (j : ℕ) :
    (fun i : Fin (j + 1) ↦ bhGeigerLeftSiblings T ω i.1) =
      let c₀ := geigerArgmin (ω.1 []).1 (fun c ω' ↦ ω'.2 [c])
        (bhRootChildPop (T - (ω.1 []).2)) ω
      Fin.cons
        (geigerLeftCount (ω.1 []).1 (fun c ω' ↦ ω'.2 [c])
          (bhRootChildPop (T - (ω.1 []).2)) ω)
        (fun i : Fin j ↦
          bhGeigerLeftSiblings (T - (ω.1 []).2) (bhUnifShift [c₀] ω) i.1) := by
  ext i; refine Fin.cases ?_ (fun i ↦ bhGeigerLeftSiblings_cons_succ ht hpos hfin hinj i.1) i
  exact bhGeigerLeftSiblings_cons_zero ht hpos hfin hinj

end AncestralMarkersAndSelection

end Papers.arxiv_2309_05998
