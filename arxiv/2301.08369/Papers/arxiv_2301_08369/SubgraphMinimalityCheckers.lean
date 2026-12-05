module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -G. Caputo, A. Knippel, "Eigenvectors of
   graph Laplacians: a landscape", arXiv:2301.08369 (v1), https://arxiv.org/abs/2301.08369.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08369.LandscapeCatalog

/-!
# Verified Fraction-Free Non-Softness and Subgraph Minimality Checkers

Provides decidable fraction-free full-column-rank non-softness certification (`checkNonSoftInt`)
and proper connected subgraph exhaustion (`checkProperSubgraphsNonSoft`), together with soundness
proofs `not_isLambdaSoftGraph_of_checkNonSoftInt` and `isLambdaSoftMinimal_of_check`, certifying
minimality of `5.22`, `6.73`, `6.93`, and `6.70` (`ck.tex:1410-1595`) under standard Lean axioms.
-/

public section

open scoped Matrix BigOperators SimpleGraph

namespace Papers.arxiv_2301_08369

section SubgraphMinimalityCheckers

/-- Real dot product of an integer row `r : List ℤ` and a real list `x : List ℝ`. -/
@[expose] def dotList : List ℤ → List ℝ → ℝ
  | a :: rs, b :: xs => (a : ℝ) * b + dotList rs xs
  | _, _ => 0

private lemma dotList_eq_zero_of_all_zero :
    ∀ (r : List ℤ) (xs : List ℝ), (∀ z ∈ xs, z = 0) → dotList r xs = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: rs, x :: xs, h => by
    simp only [dotList, h x List.mem_cons_self, mul_zero, zero_add]
    exact dotList_eq_zero_of_all_zero rs xs fun z hz ↦ h z (List.mem_cons_of_mem x hz)

/-- Delete index `s` from a list. -/
@[expose] def removeAt {α : Type*} : ℕ → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | s + 1, x :: xs => x :: removeAt s xs

private lemma removeAt_length {α : Type*} (s : ℕ) (l : List α) (hs : s < l.length) :
    (removeAt s l).length = l.length - 1 := by
  induction s generalizing l with
  | zero => cases l <;> simp_all [removeAt]
  | succ s ih =>
    cases l with
    | nil => simp at hs
    | cons a t => simp_all [removeAt]; omega

private lemma dotList_removeAt (r : List ℤ) (x : List ℝ) (s : ℕ) (hs : x.getD s 0 = 0) :
    dotList (removeAt s r) (removeAt s x) = dotList r x := by
  induction s generalizing r x with
  | zero =>
    cases r with
    | nil => cases x <;> simp [removeAt, dotList]
    | cons a rs =>
      cases x with
      | nil => simp [removeAt, dotList]
      | cons b xs => simp_all [removeAt, dotList]
  | succ s ih =>
    cases r with
    | nil => cases x <;> simp [removeAt, dotList]
    | cons a rs =>
      cases x with
      | nil => simp [removeAt, dotList]
      | cons b xs =>
        simp only [removeAt, dotList]
        rw [ih rs xs (by simpa using hs)]

private lemma eq_zero_of_mem_removeAt {x : List ℝ} {s : ℕ} (hs : s < x.length)
    (h0 : x.getD s 0 = 0) (hrem : ∀ z ∈ removeAt s x, z = 0) :
    ∀ z ∈ x, z = 0 := by
  induction s generalizing x with
  | zero =>
    cases x with
    | nil => simp at hs
    | cons a xs =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · simpa using h0
      · exact hrem z hmem
  | succ s ih =>
    cases x with
    | nil => simp at hs
    | cons a xs =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hrem _ List.mem_cons_self
      · exact ih (by simpa using hs) (by simpa using h0)
          (fun w hw ↦ hrem w (List.mem_cons_of_mem _ hw)) z hmem

/-- Extract the first row matching predicate `p`, returning `(prow, rest)`. -/
@[expose] def extractFirst (p : List ℤ → Bool) :
    List (List ℤ) → Option (List ℤ × List (List ℤ))
  | [] => none
  | r :: rs =>
    if p r then some (r, rs)
    else (extractFirst p rs).map fun q ↦ (q.1, r :: q.2)

private lemma extractFirst_spec {p : List ℤ → Bool} :
    ∀ {rows : List (List ℤ)} {prow : List ℤ} {rest : List (List ℤ)},
      extractFirst p rows = some (prow, rest) →
      prow ∈ rows ∧ p prow = true ∧ ∀ r ∈ rest, r ∈ rows
  | [], _, _, h => by simp [extractFirst] at h
  | r :: rs, prow, rest, h => by
    simp only [extractFirst] at h
    split_ifs at h with hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨List.mem_cons_self, hp, fun x hx ↦ List.mem_cons_of_mem r hx⟩
    · cases hex : extractFirst p rs with
      | none => simp [hex] at h
      | some q =>
        simp only [hex, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := extractFirst_spec hex
        rcases h with ⟨rfl, rfl⟩
        refine ⟨List.mem_cons_of_mem r h1, h2, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem r (h3 x hx')

/-- Pivot selector preferring small nonzero heads `±1`, then `±2`, then any nonzero head. -/
@[expose] def findPivotCol0 (rows : List (List ℤ)) : Option (List ℤ × List (List ℤ)) :=
  extractFirst (fun r ↦ r.headD 0 == 1 || r.headD 0 == -1) rows <|>
    (extractFirst (fun r ↦ r.headD 0 == 2 || r.headD 0 == -2) rows <|>
      extractFirst (fun r ↦ r.headD 0 != 0) rows)

private lemma findPivotCol0_spec {rows : List (List ℤ)} {prow : List ℤ} {rest : List (List ℤ)}
    (h : findPivotCol0 rows = some (prow, rest)) :
    prow ∈ rows ∧ prow.headD 0 ≠ 0 ∧ ∀ r ∈ rest, r ∈ rows := by
  dsimp only [findPivotCol0] at h
  cases h1 : extractFirst (fun r ↦ r.headD 0 == 1 || r.headD 0 == -1) rows with
  | some q =>
    rw [h1] at h
    dsimp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h
    have hq : q = (prow, rest) := Option.some.inj h
    subst hq
    obtain ⟨hm, hp, hr⟩ := extractFirst_spec h1
    refine ⟨hm, fun hz ↦ by rcases prow with _ | ⟨a, _⟩ <;> simp_all, hr⟩
  | none =>
    rw [h1] at h
    dsimp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h
    cases h2 : extractFirst (fun r ↦ r.headD 0 == 2 || r.headD 0 == -2) rows with
    | some q =>
      rw [h2] at h
      dsimp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h
      have hq : q = (prow, rest) := Option.some.inj h
      subst hq
      obtain ⟨hm, hp, hr⟩ := extractFirst_spec h2
      refine ⟨hm, fun hz ↦ by rcases prow with _ | ⟨a, _⟩ <;> simp_all, hr⟩
    | none =>
      rw [h2] at h
      dsimp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h
      obtain ⟨hm, hp, hr⟩ := extractFirst_spec h
      refine ⟨hm, by simpa using hp, hr⟩

/-- Fraction-free row elimination step eliminating column `0` of `r` using pivot row `prow`. -/
@[expose] def elimRow (prow r : List ℤ) : List ℤ :=
  let pv := prow.headD 0
  let rv := r.headD 0
  if rv == 0 then r.tail
  else List.zipWith (fun a b ↦ pv * b - rv * a) prow.tail r.tail

private lemma elimRow_length {pv rv : ℤ} {ps rs : List ℤ} {k : ℕ}
    (hps : ps.length = k) (hrs : rs.length = k) :
    (elimRow (pv :: ps) (rv :: rs)).length = k := by
  unfold elimRow
  simp only [List.headD_cons, List.tail_cons]
  by_cases hrv : (rv == 0) = true
  · simp [hrv, hrs]
  · simp [hrv, hps, hrs]

private lemma dotList_zipWith_elim (pv rv : ℤ) :
    ∀ (ps rs : List ℤ) (xs : List ℝ),
      ps.length = xs.length → rs.length = xs.length →
      dotList (List.zipWith (fun a b ↦ pv * b - rv * a) ps rs) xs =
        (pv : ℝ) * dotList rs xs - (rv : ℝ) * dotList ps xs
  | [], [], [], _, _ => by simp [dotList]
  | a :: ps, b :: rs, x :: xs, hp, hr => by
    simp only [List.zipWith_cons_cons, dotList, Int.cast_sub, Int.cast_mul]
    rw [dotList_zipWith_elim pv rv ps rs xs (by simpa using hp) (by simpa using hr)]
    ring
  | _ :: _, _, [], hp, _ => by simp at hp
  | _, _ :: _, [], _, hr => by simp at hr
  | [], _, _ :: _, hp, _ => by simp at hp
  | _, [], _ :: _, _, hr => by simp at hr

private lemma dotList_elimRow {pv rv : ℤ} {ps rs : List ℤ} {x₀ : ℝ} {xs : List ℝ}
    (hps : ps.length = xs.length) (hrs : rs.length = xs.length)
    (hp0 : dotList (pv :: ps) (x₀ :: xs) = 0) (hr0 : dotList (rv :: rs) (x₀ :: xs) = 0) :
    dotList (elimRow (pv :: ps) (rv :: rs)) xs = 0 := by
  unfold elimRow
  simp only [List.headD_cons, List.tail_cons]
  by_cases hrv : rv = 0
  · subst hrv; simpa [dotList] using hr0
  · have hbeq : (rv == 0) = false := beq_false_of_ne hrv
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [dotList_zipWith_elim pv rv ps rs xs hps hrs]
    simp only [dotList] at hp0 hr0
    linear_combination (pv : ℝ) * hr0 - (rv : ℝ) * hp0

/-- Fraction-free full-column-rank check for an integer matrix with `k` columns. -/
@[expose] def fullColRankInt : ℕ → List (List ℤ) → Bool
  | 0, _ => true
  | k + 1, rows =>
    match findPivotCol0 rows with
    | none => false
    | some (prow, rest) => fullColRankInt k (rest.map (elimRow prow))

private lemma eq_zero_of_fullColRankInt :
    ∀ (k : ℕ) (rows : List (List ℤ)) (x : List ℝ),
      (∀ r ∈ rows, r.length = k) → x.length = k →
      fullColRankInt k rows = true → (∀ r ∈ rows, dotList r x = 0) →
      ∀ z ∈ x, z = 0
  | 0, _, x, _, hxlen, _, _ => by
    cases x with
    | nil => simp
    | cons _ _ => simp at hxlen
  | k + 1, rows, x, hrlen, hxlen, hrank, hdot => by
    cases x with
    | nil => simp at hxlen
    | cons x₀ xs =>
      simp only [fullColRankInt] at hrank
      cases hpf : findPivotCol0 rows with
      | none => simp [hpf] at hrank
      | some q =>
        rcases q with ⟨prow, rest⟩
        simp only [hpf] at hrank
        obtain ⟨hp_mem, hp_ne, hrest⟩ := findPivotCol0_spec hpf
        have hplen : prow.length = k + 1 := hrlen prow hp_mem
        cases prow with
        | nil => simp at hplen
        | cons pv ps =>
          have hxs_len : xs.length = k := by simpa using hxlen
          have hps_len : ps.length = k := by simpa using hplen
          have hxs_zero : ∀ z ∈ xs, z = 0 := by
            refine eq_zero_of_fullColRankInt k (rest.map (elimRow (pv :: ps))) xs ?_ hxs_len
              hrank ?_
            · intro r' hr'
              rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
              have hr_len := hrlen r (hrest r hr)
              cases r with
              | nil => simp at hr_len
              | cons rv rs => exact elimRow_length hps_len (by simpa using hr_len)
            · intro r' hr'
              rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
              have hr_len := hrlen r (hrest r hr)
              cases r with
              | nil => simp at hr_len
              | cons rv rs =>
                exact dotList_elimRow (hps_len.trans hxs_len.symm)
                  ((by simpa using hr_len : rs.length = k).trans hxs_len.symm)
                  (hdot (pv :: ps) hp_mem) (hdot (rv :: rs) (hrest _ hr))
          have hprow_dot := hdot (pv :: ps) hp_mem
          simp only [dotList, dotList_eq_zero_of_all_zero ps xs hxs_zero, add_zero] at hprow_dot
          have hpv_ne : (pv : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by simpa using hp_ne)
          have hx₀ : x₀ = 0 := (mul_eq_zero.mp hprow_dot).resolve_left hpv_ne
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz_xs
          · exact hx₀
          · exact hxs_zero z hz_xs

/-- Elementary single-edge Laplacian matrix entry `(i, j)` for edge `p`. -/
@[expose] def edgeLapEntry (p : ℕ × ℕ) (i j : ℕ) : ℤ :=
  (if i == p.1 then (if j == p.1 then 1 else if j == p.2 then -1 else 0) else 0) +
    (if i == p.2 then (if j == p.2 then 1 else if j == p.1 then -1 else 0) else 0)

/-- Matrix entry `(i, j)` of `(mkFinGraph k es).lapMatrix ℤ - lam • 1`. -/
@[expose] def lapMinusLamEntry (es : List (ℕ × ℕ)) (lam : ℤ) (i j : ℕ) : ℤ :=
  (if i == j then -lam else 0) + (es.map (edgeLapEntry · i j)).sum

/-- Rows of `(mkFinGraph k es).lapMatrix ℤ - lam • 1`. -/
@[expose] def lapMinusLamRows (k : ℕ) (es : List (ℕ × ℕ)) (lam : ℤ) : List (List ℤ) :=
  (List.range k).map fun i ↦ (List.range k).map fun j ↦ lapMinusLamEntry es lam i j

/-- Strict lexicographic sortedness check for edge lists `es : List (ℕ × ℕ)`. -/
@[expose] def edgesStrictlySorted : List (ℕ × ℕ) → Bool
  | [] | [_] => true
  | p :: q :: rest =>
      (p.1 < q.1 || (p.1 == q.1 && p.2 < q.2)) && edgesStrictlySorted (q :: rest)

/-- Decidable check proving `mkFinGraph k es` is NOT `lam`-soft via full-column-rank checks
on `k - 1` columns for every candidate soft node `s < k`. -/
@[expose] def checkNonSoftInt (k : ℕ) (es : List (ℕ × ℕ)) (lam : ℤ) : Bool :=
  let rows := lapMinusLamRows k es lam
  0 < k && es.all (fun p ↦ p.1 < p.2 && p.2 < k) && edgesStrictlySorted es &&
    (List.range k).all fun s ↦ fullColRankInt (k - 1) (rows.map (removeAt s))

private lemma dotList_map_range (k : ℕ) (f : ℕ → ℤ) (x : Fin k → ℝ) :
    dotList ((List.range k).map f) (List.ofFn x) = ∑ j : Fin k, (f j.1 : ℝ) * x j := by
  induction k generalizing f with
  | zero => simp [dotList]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.ofFn_succ, dotList,
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    congr 1
    simpa [Function.comp_def] using ih (fun m ↦ f (m + 1)) (fun j ↦ x j.succ)

private lemma sum_edgeLapEntry_mul {k : ℕ} (x : Fin k → ℝ) (i : Fin k) {p : ℕ × ℕ}
    (ha : p.1 < k) (hb : p.2 < k) (hlt : p.1 < p.2) :
    (∑ j : Fin k, (edgeLapEntry p i.1 j.1 : ℝ) * x j) =
      ∑ j : Fin k, if (i.1 = p.1 ∧ j.1 = p.2) ∨ (i.1 = p.2 ∧ j.1 = p.1) then x i - x j else 0 := by
  have h1 : ∀ c : Fin k, (∑ j : Fin k, (if j.1 = c.1 then x j else 0)) = x c := fun c ↦ by
    rw [Finset.sum_eq_single c]
    · simp
    · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj
    · intro h; exact absurd (Finset.mem_univ c) h
  have hp12 : p.1 ≠ p.2 := by omega
  by_cases hi1 : i.1 = p.1
  · have hi2 : i.1 ≠ p.2 := by omega
    have hlhs : (∑ j : Fin k, (edgeLapEntry p i.1 j.1 : ℝ) * x j) =
        x ⟨p.1, ha⟩ - x ⟨p.2, hb⟩ := by
      have hterm : ∀ j : Fin k, (edgeLapEntry p i.1 j.1 : ℝ) * x j =
          (if j.1 = p.1 then x j else 0) - (if j.1 = p.2 then x j else 0) := fun j ↦ by
        simp only [edgeLapEntry, hi1, beq_self_eq_true, ↓reduceIte]
        by_cases hj1 : j.1 = p.1
        · simp [hj1, hp12]
        · by_cases hj2 : j.1 = p.2
          · simp [hj2, hp12, hp12.symm]
          · simp [hj1, hj2]
      simp_rw [hterm, Finset.sum_sub_distrib]
      rw [h1 ⟨p.1, ha⟩, h1 ⟨p.2, hb⟩]
    have hrhs : (∑ j : Fin k, if (i.1 = p.1 ∧ j.1 = p.2) ∨ (i.1 = p.2 ∧ j.1 = p.1) then
        x i - x j else 0) = x ⟨p.1, ha⟩ - x ⟨p.2, hb⟩ := by
      rw [Finset.sum_eq_single (⟨p.2, hb⟩ : Fin k)]
      · simp [show i = ⟨p.1, ha⟩ from Fin.ext hi1]
      · intro j _ hj; refine ite_eq_right_iff.mpr fun hc ↦ ?_
        rcases hc with ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd (Fin.ext h) hj
        · exact absurd h hi2
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs, hrhs]
  · by_cases hi2 : i.1 = p.2
    · have hlhs : (∑ j : Fin k, (edgeLapEntry p i.1 j.1 : ℝ) * x j) =
          x ⟨p.2, hb⟩ - x ⟨p.1, ha⟩ := by
        have hterm : ∀ j : Fin k, (edgeLapEntry p i.1 j.1 : ℝ) * x j =
            (if j.1 = p.2 then x j else 0) - (if j.1 = p.1 then x j else 0) := fun j ↦ by
          simp only [edgeLapEntry, hi2, beq_self_eq_true, ↓reduceIte]
          by_cases hj2 : j.1 = p.2
          · simp [hj2, hp12.symm]
          · by_cases hj1 : j.1 = p.1
            · simp [hj1, hp12, hp12.symm]
            · simp [hj1, hj2]
        simp_rw [hterm, Finset.sum_sub_distrib]
        rw [h1 ⟨p.2, hb⟩, h1 ⟨p.1, ha⟩]
      have hrhs : (∑ j : Fin k, if (i.1 = p.1 ∧ j.1 = p.2) ∨ (i.1 = p.2 ∧ j.1 = p.1) then
          x i - x j else 0) = x ⟨p.2, hb⟩ - x ⟨p.1, ha⟩ := by
        rw [Finset.sum_eq_single (⟨p.1, ha⟩ : Fin k)]
        · simp [show i = ⟨p.2, hb⟩ from Fin.ext hi2]
        · intro j _ hj; refine ite_eq_right_iff.mpr fun hc ↦ ?_
          rcases hc with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h hi1
          · exact absurd (Fin.ext h) hj
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hlhs, hrhs]
    · have hlhs : (∑ j : Fin k, (edgeLapEntry p i.1 j.1 : ℝ) * x j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          simp [edgeLapEntry, beq_false_of_ne hi1, beq_false_of_ne hi2]
      have hrhs : (∑ j : Fin k, if (i.1 = p.1 ∧ j.1 = p.2) ∨ (i.1 = p.2 ∧ j.1 = p.1) then
          x i - x j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦
          ite_eq_right_iff.mpr fun hc ↦ by rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
      rw [hlhs, hrhs]

private lemma sum_lapEdgeSum_mul {k : ℕ} (x : Fin k → ℝ) (i : Fin k) : ∀ (es : List (ℕ × ℕ)),
    (∀ p ∈ es, p.1 < p.2 ∧ p.2 < k) → es.Nodup →
    (∑ j : Fin k, ((es.map (edgeLapEntry · i.1 j.1)).sum : ℝ) * x j) =
      ∑ j : Fin k, if (mkFinGraph k es).Adj i j then x i - x j else 0
  | [], _, _ => by simp [mkFinGraph_adj]
  | p :: rest, hes, hnodup => by
    have hp := hes p List.mem_cons_self
    have ha : p.1 < k := Nat.lt_trans hp.1 hp.2
    have hsplit : ∀ j : Fin k,
        (if (mkFinGraph k (p :: rest)).Adj i j then x i - x j else 0) =
        (if (i.1 = p.1 ∧ j.1 = p.2) ∨ (i.1 = p.2 ∧ j.1 = p.1) then x i - x j else 0) +
        (if (mkFinGraph k rest).Adj i j then x i - x j else 0) := by
      intro j
      have hadj_top : (mkFinGraph k (p :: rest)).Adj i j ↔
          ((i.1 = p.1 ∧ j.1 = p.2) ∨ (i.1 = p.2 ∧ j.1 = p.1)) ∨ (mkFinGraph k rest).Adj i j := by
        simp only [mkFinGraph_adj, List.mem_cons]
        constructor
        · rintro ⟨hne, q, rfl | hq, hd⟩
          · exact Or.inl (hd.elim (fun h ↦ Or.inl ⟨h.1.symm, h.2.symm⟩)
              fun h ↦ Or.inr ⟨h.2.symm, h.1.symm⟩)
          · exact Or.inr ⟨hne, q, hq, hd⟩
        · rintro (hc | ⟨hne, q, hq, hd⟩)
          · exact ⟨fun heq ↦ by rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;>
                have := congrArg Fin.val heq <;> omega, p, Or.inl rfl,
              hc.elim (fun h ↦ Or.inl ⟨h.1.symm, h.2.symm⟩) fun h ↦ Or.inr ⟨h.2.symm, h.1.symm⟩⟩
          · exact ⟨hne, q, Or.inr hq, hd⟩
      have hdisj : ¬ (((i.1 = p.1 ∧ j.1 = p.2) ∨ (i.1 = p.2 ∧ j.1 = p.1)) ∧
          (mkFinGraph k rest).Adj i j) := by
        rintro ⟨hc, hr⟩
        rw [mkFinGraph_adj] at hr
        rcases hr.2 with ⟨q, hq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> rcases hc with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · exact (List.nodup_cons.mp hnodup).1 (Prod.ext (h1.trans hi) (h2.trans hj) ▸ hq)
        · have := (hes q (List.mem_cons_of_mem p hq)).1; omega
        · have := (hes q (List.mem_cons_of_mem p hq)).1; omega
        · exact (List.nodup_cons.mp hnodup).1 (Prod.ext (h1.trans hj) (h2.trans hi) ▸ hq)
      by_cases hpj : (i.1 = p.1 ∧ j.1 = p.2) ∨ (i.1 = p.2 ∧ j.1 = p.1)
      · have hnr : ¬ (mkFinGraph k rest).Adj i j := fun h ↦ hdisj ⟨hpj, h⟩
        simp only [hpj, hnr, hadj_top.mpr (Or.inl hpj), ↓reduceIte, add_zero]
      · have hiff : (mkFinGraph k (p :: rest)).Adj i j ↔ (mkFinGraph k rest).Adj i j :=
          ⟨fun h ↦ (hadj_top.mp h).resolve_left hpj, fun h ↦ hadj_top.mpr (Or.inr h)⟩
        simp only [hpj, hiff, ↓reduceIte, zero_add]
    simp_rw [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib, hsplit,
      Finset.sum_add_distrib]
    rw [sum_edgeLapEntry_mul x i ha hp.2 hp.1, sum_lapEdgeSum_mul x i rest
      (fun q hq ↦ hes q (List.mem_cons_of_mem _ hq)) (List.nodup_cons.mp hnodup).2]

private lemma getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma idxOf_getElem_of_nodup {α : Type*} [BEq α] [LawfulBEq α]
    {l : List α} (hl : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.idxOf l[i] = i := by
  have hk : l.idxOf l[i] < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  exact (hl.getElem_inj_iff).mp (List.getElem_idxOf hk)

private lemma esSorted_mem_lt {p q : ℕ × ℕ} {rest : List (ℕ × ℕ)}
    (hs : edgesStrictlySorted (p :: rest) = true) (hq : q ∈ rest) :
    p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  induction rest generalizing p with
  | nil => simp at hq
  | cons r tl ih =>
    simp only [edgesStrictlySorted, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hs
    rcases List.mem_cons.mp hq with rfl | htl
    · exact hs.1
    · have := ih hs.2 htl; omega

private lemma esSorted_nodup :
    ∀ {es : List (ℕ × ℕ)}, edgesStrictlySorted es = true → es.Nodup
  | [], _ => List.nodup_nil
  | p :: rest, hs => List.nodup_cons.mpr ⟨fun hm ↦ by have := esSorted_mem_lt hs hm; omega,
      esSorted_nodup (match rest with | [] => rfl | _ :: _ => ((Bool.and_eq_true _ _).mp hs).2)⟩

/-- Soundness of `checkNonSoftInt`: if `checkNonSoftInt k es lam = true`, then
`mkFinGraph k es` is not `lam`-soft. -/
theorem not_isLambdaSoftGraph_of_checkNonSoftInt {k : ℕ} {es : List (ℕ × ℕ)} {lam : ℤ}
    (h : checkNonSoftInt k es lam = true) :
    ¬ IsLambdaSoftGraph (mkFinGraph k es) (lam : ℝ) := by
  classical
  simp only [checkNonSoftInt, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hkpos, hes_bounds⟩, hsorted⟩, hrank⟩ := h
  have hnodup : es.Nodup := esSorted_nodup hsorted
  rw [isLambdaSoftGraph_iff]
  rintro ⟨x, hx, s, hxs⟩
  have hrow_dot : ∀ i : Fin k,
      dotList ((List.range k).map fun j ↦ lapMinusLamEntry es lam i.1 j) (List.ofFn x) = 0 := by
    intro i
    rw [dotList_map_range]
    have hdiag : (∑ j : Fin k, (if i.1 = j.1 then -(lam : ℝ) else 0) * x j) =
        -((lam : ℝ) * x i) := by
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hj; simp [show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h).symm]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hL : (∑ j : Fin k, if (mkFinGraph k es).Adj i j then x i - x j else 0) =
        (lam : ℝ) * x i := by
      have hm := congr_fun hx.mulVec_eq i
      rw [SimpleGraph.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul] at hm
      rw [← Finset.sum_filter]
      exact (Finset.sum_congr (by ext j; simp [SimpleGraph.mem_neighborFinset])
        fun _ _ ↦ rfl).trans hm
    simp_rw [lapMinusLamEntry, Int.cast_add, add_mul, Finset.sum_add_distrib]
    have hite : (∑ j : Fin k, (if i.1 = j.1 then -(lam : ℝ) else 0) * x j) =
        (∑ j : Fin k, ((if i.1 == j.1 then -lam else 0 : ℤ) : ℝ) * x j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i.1 = j.1 <;> simp [hij]
    rw [← hite, hdiag, sum_lapEdgeSum_mul x i es hes_bounds hnodup, hL, neg_add_cancel]
  have hs_zero : (List.ofFn x).getD s.1 0 = 0 := by
    have hslt : s.1 < (List.ofFn x).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hslt, Option.getD_some,
      List.getElem_ofFn, hxs]
  have hrem_zero : ∀ z ∈ removeAt s.1 (List.ofFn x), z = 0 := by
    refine eq_zero_of_fullColRankInt (k - 1)
      ((lapMinusLamRows k es lam).map (removeAt s.1)) (removeAt s.1 (List.ofFn x)) ?_
      (removeAt_length s.1 (List.ofFn x) (by simp [s.isLt]) |>.trans (by simp))
      (hrank s.1 (List.mem_range.mpr s.isLt)) ?_
    · intro r' hr'
      rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
      rcases List.mem_map.mp hr with ⟨i, _, rfl⟩
      exact removeAt_length s.1 _ (by simp [s.isLt]) |>.trans (by simp)
    · intro r' hr'
      rcases List.mem_map.mp hr' with ⟨r, hr, rfl⟩
      rcases List.mem_map.mp hr with ⟨i, hi, rfl⟩
      rw [dotList_removeAt _ _ s.1 hs_zero]
      exact hrow_dot ⟨i, List.mem_range.mp hi⟩
  have hall_zero := eq_zero_of_mem_removeAt (by simp [s.isLt]) hs_zero hrem_zero
  apply hx.ne_zero
  ext i
  have hmem : x i ∈ List.ofFn x := by
    have hi : i.1 < (List.ofFn x).length := by simp [i.isLt]
    rw [← (List.getElem_ofFn (f := x) hi : (List.ofFn x)[i.1] = x i)]
    exact List.getElem_mem hi
  exact hall_zero (x i) hmem

/-- Branch-and-bound recursive sublist universal check of length `≥ need` (recursion depth
equals `l.length`, avoiding `2 ^ l.length` list allocation and `maxRecDepth` blowup). -/
@[expose] def checkSublistsNeeded {α : Type*} (need : ℕ) (p : List α → Bool) : List α → Bool
  | [] => if 0 < need then true else p []
  | a :: rest =>
    if rest.length + 1 < need then true
    else checkSublistsNeeded need p rest &&
      checkSublistsNeeded (need - 1) (fun sub ↦ p (a :: sub)) rest

private lemma checkSublistsNeeded_sound {α : Type*} :
    ∀ (l sub : List α) (need : ℕ) (p : List α → Bool),
      sub.Sublist l → need ≤ sub.length →
      checkSublistsNeeded need p l = true → p sub = true
  | [], sub, need, p, hsub, hlen, hchk => by
    obtain rfl := List.sublist_nil.mp hsub
    have h0 : ¬ 0 < need := by simp at hlen; omega
    simpa [checkSublistsNeeded, h0] using hchk
  | a :: rest, sub, need, p, hsub, hlen, hchk => by
    have hle_len : need ≤ (a :: rest).length := hlen.trans hsub.length_le
    have hnot : ¬ rest.length + 1 < need := by simp at hle_len; omega
    simp only [checkSublistsNeeded, hnot, ↓reduceIte, Bool.and_eq_true] at hchk
    cases hsub with
    | cons _ h => exact checkSublistsNeeded_sound rest sub need p h hlen hchk.1
    | cons_cons _ h =>
      exact checkSublistsNeeded_sound rest _ (need - 1) (fun s ↦ p (a :: s)) h
        (by simp at hlen; omega) hchk.2

/-- Tail-recursive list universal check avoiding non-tail `Bool.and` stack depth in reduction. -/
@[expose] def listAllTail {α : Type*} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => if p x then listAllTail p xs else false

private lemma listAllTail_eq_all {α : Type*} (p : α → Bool) :
    ∀ l : List α, listAllTail p l = l.all p
  | [] => rfl
  | x :: xs => by
    simp only [listAllTail, List.all_cons, listAllTail_eq_all p xs]
    cases p x <;> rfl

/-- Iterative BFS reachability set from vertex `0` within `t` steps along edges `es`. -/
@[expose] def reachIter (n : ℕ) (es : List (ℕ × ℕ)) : ℕ → List ℕ
  | 0 => [0]
  | t + 1 =>
    let vis := reachIter n es t
    (List.range n).filter fun v ↦
      vis.contains v ||
        es.any fun p ↦ (p.1 == v && vis.contains p.2) || (p.2 == v && vis.contains p.1)

/-- Decidable check that every proper connected subgraph of `mkFinGraph n es` with at least
`max 3 lam` vertices fails to be `lam`-soft. -/
@[expose] def checkProperSubgraphsNonSoft (n : ℕ) (es : List (ℕ × ℕ)) (lam : ℤ) : Bool :=
  let minK := max 3 (if 0 ≤ lam then lam.toNat else 0)
  checkSublistsNeeded minK (fun vs ↦
    let k := vs.length
    let esInd := es.filter fun p ↦ vs.contains p.1 && vs.contains p.2
    checkSublistsNeeded (k - 1) (fun ek ↦
      if k == n && ek.length == es.length then true
      else
        let er := ek.map fun p ↦ (vs.idxOf p.1, vs.idxOf p.2)
        let vis := reachIter k er (k - 1)
        if listAllTail (vis.contains ·) (List.range k) then checkNonSoftInt k er lam else true)
      esInd)
    (List.range n)

private lemma reachIter_mono {k : ℕ} {es : List (ℕ × ℕ)} {t u : ℕ} (hu : u < k)
    (h : (reachIter k es t).contains u = true) :
    (reachIter k es (t + 1)).contains u = true := by
  simp only [reachIter, List.contains_eq_mem, List.mem_filter, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨hu, Or.inl h⟩

private lemma connected_card_le_edgeFinset_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := hconn.nonempty
  have hwalk : ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty →
      ∃ a ∈ S, ∃ b ∈ Finset.univ \ S, G.Adj a b := by
    intro S hS hSc
    obtain ⟨u, hu⟩ := hS
    obtain ⟨w, hw⟩ := hSc
    obtain ⟨p⟩ := hconn u w
    have aux : ∀ {x z : V}, G.Walk x z → x ∈ S → z ∉ S →
        ∃ a ∈ S, ∃ b ∈ Finset.univ \ S, G.Adj a b := by
      intro x z q hx hz
      induction q with
      | nil => exact absurd hx hz
      | @cons x y _ hxy _ ih =>
        by_cases hy : y ∈ S
        · exact ih hy hz
        · exact ⟨x, hx, y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩, hxy⟩
    exact aux p hu (Finset.mem_sdiff.mp hw).2
  let P : ℕ → Prop := fun m ↦
    ∃ S : Finset V, S.card = m ∧ v₀ ∈ S ∧
      m ≤ 1 + (G.edgeFinset.filter fun e : Sym2 V ↦ ∀ v ∈ e, v ∈ S).card
  have hP : ∀ m, 1 ≤ m → m ≤ Fintype.card V → P m := by
    intro m hm1 hmle
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm1 with h1 | hmgt
      · refine ⟨{v₀}, by simp [← h1], Finset.mem_singleton_self _, by omega⟩
      · obtain ⟨S, hScard, hv₀, hSm⟩ := ih (by omega) (by omega)
        have hSc : (Finset.univ \ S).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro he
          have huniv : Finset.univ ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp he
          have := (Finset.card_le_card huniv).trans_eq hScard
          rw [Finset.card_univ] at this
          omega
        obtain ⟨a, ha, b, hb, hab⟩ := hwalk S ⟨v₀, hv₀⟩ hSc
        have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
        let S' := insert b S
        let F := G.edgeFinset.filter fun e : Sym2 V ↦ ∀ v ∈ e, v ∈ S
        let F' := G.edgeFinset.filter fun e : Sym2 V ↦ ∀ v ∈ e, v ∈ S'
        have hF_sub : F ⊆ F' := by
          intro e he
          simp only [F, F', Finset.mem_filter] at he ⊢
          exact ⟨he.1, fun v hv ↦ Finset.mem_insert_of_mem (he.2 v hv)⟩
        have he_mem : s(a, b) ∈ F' := by
          simp only [F', Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          refine ⟨hab, fun v hv ↦ ?_⟩
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact Finset.mem_insert_of_mem ha
          · exact Finset.mem_insert_self _ _
        have he_nmem : s(a, b) ∉ F := by
          simp only [F, Finset.mem_filter]
          intro h
          exact hbS (h.2 b (by simp))
        have hF_lt : F.card < F'.card :=
          Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hF_sub, fun heq ↦ he_nmem (heq ▸ he_mem)⟩)
        refine ⟨S', by rw [Finset.card_insert_of_notMem hbS, hScard],
          Finset.mem_insert_of_mem hv₀, ?_⟩
        change m + 1 ≤ 1 + F'.card
        exact Nat.le_trans (Nat.succ_le_succ hSm) (Nat.add_le_add_left hF_lt 1)
  obtain ⟨S, _, _, hbound⟩ := hP (Fintype.card V) Fintype.card_pos le_rfl
  have hsub : (G.edgeFinset.filter fun e : Sym2 V ↦ ∀ v ∈ e, v ∈ S) ⊆ G.edgeFinset :=
    Finset.filter_subset _ _
  have := Finset.card_le_card hsub
  omega

private lemma reachIter_complete {k : ℕ} {es : List (ℕ × ℕ)} (hk : 0 < k)
    (hconn : (mkFinGraph k es).Connected) (u : Fin k) :
    (reachIter k es (k - 1)).contains u.1 = true := by
  let reachSet : ℕ → Finset (Fin k) := fun t ↦
    Finset.univ.filter fun v : Fin k ↦ (reachIter k es t).contains v.1
  have hsub : ∀ t, reachSet t ⊆ reachSet (t + 1) := fun t v hv ↦ by
    simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact reachIter_mono v.isLt hv
  have h0_mem : (⟨0, hk⟩ : Fin k) ∈ reachSet 0 := by
    simp [reachSet, reachIter]
  have hstep_lt : ∀ t, reachSet t ≠ Finset.univ → (reachSet t).card < (reachSet (t + 1)).card := by
    intro t hne
    have hnot : ∃ w : Fin k, w ∉ reachSet t := by
      by_contra h; push Not at h
      exact hne (Finset.eq_univ_iff_forall.mpr h)
    obtain ⟨w, hw⟩ := hnot
    obtain ⟨p⟩ := hconn ⟨0, hk⟩ w
    have h0_t : (⟨0, hk⟩ : Fin k) ∈ reachSet t := by
      clear hne w hw p
      induction t with
      | zero => exact h0_mem
      | succ s ih => exact hsub s ih
    have hex : ∃ a b : Fin k, (mkFinGraph k es).Adj a b ∧ a ∈ reachSet t ∧ b ∉ reachSet t := by
      have hwalk : ∀ {a c : Fin k}, (mkFinGraph k es).Walk a c →
          a ∈ reachSet t → c ∉ reachSet t →
          ∃ u v : Fin k, (mkFinGraph k es).Adj u v ∧ u ∈ reachSet t ∧ v ∉ reachSet t := by
        intro a c q ha hc
        induction q with
        | nil => exact absurd ha hc
        | @cons u v _ huv _ ih =>
          by_cases hv : v ∈ reachSet t
          · exact ih hv hc
          · exact ⟨u, v, huv, ha, hv⟩
      exact hwalk p h0_t hw
    obtain ⟨a, b, hadj, ha, hb⟩ := hex
    have hb1 : b ∈ reachSet (t + 1) := by
      simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      simp only [reachIter, List.contains_eq_mem, List.mem_filter, List.mem_range, b.isLt,
        true_and, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq]
      right
      rw [mkFinGraph_adj] at hadj
      rcases hadj.2 with ⟨p, hp, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨p, hp, Or.inr ⟨h2, by simpa [h1] using ha⟩⟩
      · exact ⟨p, hp, Or.inl ⟨h1, by simpa [h2] using ha⟩⟩
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub t, fun heq ↦ hb (heq ▸ hb1)⟩)
  have hcard : ∀ t, reachSet t = Finset.univ ∨ t + 1 ≤ (reachSet t).card := by
    intro t
    induction t with
    | zero =>
      right
      exact Finset.card_pos.mpr ⟨⟨0, hk⟩, h0_mem⟩
    | succ t ih =>
      rcases ih with huniv | hle
      · left
        exact Finset.eq_univ_iff_forall.mpr fun v ↦ hsub t (huniv ▸ Finset.mem_univ v)
      · by_cases heq : reachSet t = Finset.univ
        · left
          exact Finset.eq_univ_iff_forall.mpr fun v ↦ hsub t (heq ▸ Finset.mem_univ v)
        · right
          have hlt := hstep_lt t heq
          omega
  rcases hcard (k - 1) with huniv | hle
  · have hu : u ∈ reachSet (k - 1) := huniv ▸ Finset.mem_univ u
    simpa [reachSet] using hu
  · have hle_k : (reachSet (k - 1)).card ≤ k :=
      (Finset.card_le_univ _).trans_eq (Finset.card_fin k)
    have heq_k : (reachSet (k - 1)).card = k := by omega
    have huniv := Finset.eq_univ_of_card _ (heq_k.trans (Finset.card_fin k).symm)
    have hu : u ∈ reachSet (k - 1) := huniv ▸ Finset.mem_univ u
    simpa [reachSet] using hu

/-- Soundness of `checkProperSubgraphsNonSoft`: certifies
`IsLambdaSoftMinimal (mkFinGraph n es) lam`. -/
theorem isLambdaSoftMinimal_of_check {n : ℕ} {es : List (ℕ × ℕ)} {lam : ℤ}
    (hconn : checkConnected n es = true)
    (hsoft : IsLambdaSoftGraph (mkFinGraph n es) (lam : ℝ))
    (hsub : checkProperSubgraphsNonSoft n es lam = true) :
    IsLambdaSoftMinimal (mkFinGraph n es) (lam : ℝ) := by
  classical
  rw [isLambdaSoftMinimal_iff]
  refine ⟨isConnected_of_checkConnected hconn, hsoft, fun H hH _ hHconn hHsoft ↦ ?_⟩
  let vs : List ℕ :=
    (List.range n).filter fun i ↦ decide (∃ hi : i < n, (⟨i, hi⟩ : Fin n) ∈ H.verts)
  have hvs_sub : vs.Sublist (List.range n) := List.filter_sublist
  have hvs_nodup : vs.Nodup := (List.nodup_range).filter _
  have hvs_spec : ∀ i : ℕ, i ∈ vs ↔ ∃ hi : i < n, (⟨i, hi⟩ : Fin n) ∈ H.verts := by
    intro i; simp [vs, List.mem_range]
  let esInd : List (ℕ × ℕ) := es.filter fun p ↦ vs.contains p.1 && vs.contains p.2
  let ek : List (ℕ × ℕ) := esInd.filter fun p ↦
    decide (∃ (h1 : p.1 < n) (h2 : p.2 < n), H.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)
  have hek_sub : ek.Sublist esInd := List.filter_sublist
  let er : List (ℕ × ℕ) := ek.map fun p ↦ (vs.idxOf p.1, vs.idxOf p.2)
  let toV : Fin vs.length → H.verts := fun j ↦
    have hj : vs[j.1] ∈ vs := List.getElem_mem j.isLt
    let hspec := (hvs_spec vs[j.1]).mp hj
    ⟨⟨vs[j.1], hspec.1⟩, hspec.2⟩
  let invV : H.verts → Fin vs.length := fun w ↦
    ⟨vs.idxOf w.1.1, List.idxOf_lt_length_iff.mpr ((hvs_spec w.1.1).mpr ⟨w.1.2, w.2⟩)⟩
  let eH : mkFinGraph vs.length er ≃g H.coe :=
    { toFun := toV
      invFun := invV
      left_inv := fun i ↦ by
        apply Fin.ext
        change vs.idxOf vs[i.1] = i.1
        exact idxOf_getElem_of_nodup hvs_nodup i.isLt
      right_inv := fun ⟨w, hw⟩ ↦ by
        apply Subtype.ext; apply Fin.ext
        have hlt : vs.idxOf w.1 < vs.length :=
          List.idxOf_lt_length_iff.mpr ((hvs_spec w.1).mpr ⟨w.2, hw⟩)
        change vs[vs.idxOf w.1]'hlt = w.1
        exact List.getElem_idxOf hlt
      map_rel_iff' := by
        intro i j
        simp only [mkFinGraph_adj, SimpleGraph.Subgraph.coe_adj]
        constructor
        · intro hadj
          have hne : i ≠ j := fun h ↦ by subst h; exact H.coe.loopless.irrefl _ hadj
          have hG : (mkFinGraph n es).Adj (toV i).1 (toV j).1 := H.adj_sub hadj
          rw [mkFinGraph_adj] at hG
          rcases hG.2 with ⟨p, hp_es, hd⟩
          have hvi : (toV i).1.1 ∈ vs := List.getElem_mem i.isLt
          have hvj : (toV j).1.1 ∈ vs := List.getElem_mem j.isLt
          have hp_vs : p.1 ∈ vs ∧ p.2 ∈ vs := by
            rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨h1.symm ▸ hvi, h2.symm ▸ hvj⟩
            · exact ⟨h1.symm ▸ hvj, h2.symm ▸ hvi⟩
          have hp_ek : p ∈ ek := by
            refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hp_es, ?_⟩, ?_⟩
            · simp [hp_vs.1, hp_vs.2]
            · rw [decide_eq_true_eq]
              rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · refine ⟨h1.symm ▸ (toV i).1.2, h2.symm ▸ (toV j).1.2, ?_⟩
                have hp1 : (⟨p.1, h1.symm ▸ (toV i).1.2⟩ : Fin n) = (toV i).1 := Fin.ext h1
                have hp2 : (⟨p.2, h2.symm ▸ (toV j).1.2⟩ : Fin n) = (toV j).1 := Fin.ext h2
                rw [hp1, hp2]; exact hadj
              · refine ⟨h1.symm ▸ (toV j).1.2, h2.symm ▸ (toV i).1.2, ?_⟩
                have hp1 : (⟨p.1, h1.symm ▸ (toV j).1.2⟩ : Fin n) = (toV j).1 := Fin.ext h1
                have hp2 : (⟨p.2, h2.symm ▸ (toV i).1.2⟩ : Fin n) = (toV i).1 := Fin.ext h2
                rw [hp1, hp2]; exact hadj.symm
          refine ⟨hne, (vs.idxOf p.1, vs.idxOf p.2), List.mem_map.mpr ⟨p, hp_ek, rfl⟩, ?_⟩
          rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨by rw [h1]; exact idxOf_getElem_of_nodup hvs_nodup i.isLt,
              by rw [h2]; exact idxOf_getElem_of_nodup hvs_nodup j.isLt⟩
          · right; exact ⟨by rw [h1]; exact idxOf_getElem_of_nodup hvs_nodup j.isLt,
              by rw [h2]; exact idxOf_getElem_of_nodup hvs_nodup i.isLt⟩
        · rintro ⟨_, q, hq, hd⟩
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          have hpek := List.mem_filter.mp hp
          have hp_ind := List.mem_filter.mp hpek.1
          simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hp_ind hpek
          obtain ⟨h1, h2, hadj_p⟩ := hpek.2
          have hi1 : vs.idxOf p.1 < vs.length := List.idxOf_lt_length_iff.mpr hp_ind.2.1
          have hi2 : vs.idxOf p.2 < vs.length := List.idxOf_lt_length_iff.mpr hp_ind.2.2
          have hget : ∀ (k : Fin vs.length) (x : ℕ) (hx : vs.idxOf x < vs.length),
              vs.idxOf x = k.1 → vs[k.1] = x := fun k x hx hkx ↦
            calc vs[k.1] = vs.getD k.1 0 := (getD_of_lt vs 0 k.isLt).symm
              _ = vs.getD (vs.idxOf x) 0 := by rw [hkx]
              _ = vs[vs.idxOf x] := getD_of_lt vs 0 hx
              _ = x := List.getElem_idxOf hx
          change H.Adj (toV i).1 (toV j).1
          rcases hd with ⟨hqi, hqj⟩ | ⟨hqj, hqi⟩
          · have hvi : (toV i).1 = ⟨p.1, h1⟩ :=
              Fin.ext (by change vs[i.1] = p.1; exact hget i p.1 hi1 hqi)
            have hvj : (toV j).1 = ⟨p.2, h2⟩ :=
              Fin.ext (by change vs[j.1] = p.2; exact hget j p.2 hi2 hqj)
            rw [hvi, hvj]; exact hadj_p
          · have hvj : (toV j).1 = ⟨p.1, h1⟩ :=
              Fin.ext (by change vs[j.1] = p.1; exact hget j p.1 hi1 hqj)
            have hvi : (toV i).1 = ⟨p.2, h2⟩ :=
              Fin.ext (by change vs[i.1] = p.2; exact hget i p.2 hi2 hqi)
            rw [hvi, hvj]; exact hadj_p.symm }
  have hcard_eq : Fintype.card H.verts = vs.length :=
    (Fintype.card_congr eH.symm.toEquiv).trans (Fintype.card_fin vs.length)
  have h3 : 3 ≤ vs.length :=
    hcard_eq ▸ Connected.three_le_card_of_isLambdaSoftGraph hHconn hHsoft
  rcases (isLambdaSoftGraph_iff _).mp hHsoft with ⟨xH, hxH, _⟩
  have hle_lam : (lam : ℝ) ≤ (vs.length : ℝ) := by
    rw [← hcard_eq]
    exact SimpleGraph.le_card_of_lapMatrix_eigenvector H.coe hxH.ne_zero hxH.mulVec_eq
  have hminK : max 3 (if 0 ≤ lam then lam.toNat else 0) ≤ vs.length := by
    refine max_le h3 ?_
    split_ifs with h0
    · have : ((lam.toNat : ℤ) : ℝ) ≤ (vs.length : ℝ) := by
        simpa [Int.toNat_of_nonneg h0] using hle_lam
      exact_mod_cast this
    · exact Nat.zero_le _
  have hne_top : ¬ (vs.length = n ∧ ek.length = es.length) := by
    rintro ⟨hv_len, he_len⟩
    have hv_all : ∀ i ∈ List.range n,
        decide (∃ hi : i < n, (⟨i, hi⟩ : Fin n) ∈ H.verts) = true := by
      intro i hi
      have hsub_len : vs.length = (List.range n).length := by simpa using hv_len
      have hmem : vs = List.range n := List.Sublist.eq_of_length (List.filter_sublist) hsub_len
      have hi_vs : i ∈ vs := hmem ▸ hi
      have := (hvs_spec i).mp hi_vs
      exact decide_eq_true this
    have hverts : H.verts = Set.univ := by
      ext u; simp only [Set.mem_univ, iff_true]
      have hu := of_decide_eq_true (hv_all u.1 (List.mem_range.mpr u.2))
      exact hu.2
    have hek_es : List.Sublist ek es := (List.filter_sublist).trans List.filter_sublist
    have hek_eq : ek = es := hek_es.eq_of_length he_len
    apply hH; ext u v
    · simp [hverts]
    · simp only [SimpleGraph.Subgraph.top_adj]
      refine ⟨fun h ↦ H.adj_sub h, fun h ↦ ?_⟩
      rw [mkFinGraph_adj] at h
      rcases h.2 with ⟨p, hp, hd⟩
      have hp_ek := List.mem_filter.mp (hek_eq ▸ hp)
      obtain ⟨h1, h2, hadj_p⟩ := of_decide_eq_true hp_ek.2
      rcases hd with ⟨hu1, hv2⟩ | ⟨hv1, hu2⟩
      · have h1' : (⟨p.1, h1⟩ : Fin n) = u := Fin.ext hu1
        have h2' : (⟨p.2, h2⟩ : Fin n) = v := Fin.ext hv2
        rwa [← h1', ← h2']
      · have h1' : (⟨p.1, h1⟩ : Fin n) = v := Fin.ext hv1
        have h2' : (⟨p.2, h2⟩ : Fin n) = u := Fin.ext hu2
        rw [← h1', ← h2']; exact hadj_p.symm
  have her_conn : (mkFinGraph vs.length er).Connected := eH.connected_iff.mpr hHconn
  have hcard_edges : vs.length ≤ (mkFinGraph vs.length er).edgeFinset.card + 1 := by
    simpa using connected_card_le_edgeFinset_add_one (mkFinGraph vs.length er) her_conn
  have hfin_le_er : (mkFinGraph vs.length er).edgeFinset.card ≤ er.length := by
    let f : ℕ × ℕ → Sym2 (Fin vs.length) := fun q ↦
      if h : q.1 < vs.length ∧ q.2 < vs.length then s(⟨q.1, h.1⟩, ⟨q.2, h.2⟩)
      else s(⟨0, by omega⟩, ⟨0, by omega⟩)
    have hsub : (mkFinGraph vs.length er).edgeFinset ⊆ (er.map f).toFinset := by
      intro s hs
      induction s using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mkFinGraph_adj] at hs
        rcases hs.2 with ⟨q, hq, hd⟩
        simp only [List.mem_toFinset, List.mem_map]
        refine ⟨q, hq, ?_⟩
        rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hq1 : q.1 < vs.length := h1 ▸ a.isLt
          have hq2 : q.2 < vs.length := h2 ▸ b.isLt
          simp only [f, hq1, hq2, and_self, ↓reduceDIte]
          exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
        · have hq1 : q.1 < vs.length := h1 ▸ b.isLt
          have hq2 : q.2 < vs.length := h2 ▸ a.isLt
          simp only [f, hq1, hq2, and_self, ↓reduceDIte]
          exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)
    exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))
  have hek_min : vs.length - 1 ≤ ek.length := by
    have : er.length = ek.length := by simp [er]
    omega
  dsimp only [checkProperSubgraphsNonSoft] at hsub
  have hsub_item := checkSublistsNeeded_sound (List.range n) vs _ _ hvs_sub hminK hsub
  have hek_item :=
    checkSublistsNeeded_sound esInd ek (vs.length - 1) _ hek_sub hek_min hsub_item
  have hvis_conn : listAllTail ((reachIter vs.length er (vs.length - 1)).contains ·)
      (List.range vs.length) = true := by
    rw [listAllTail_eq_all, List.all_eq_true]
    intro i hi
    exact reachIter_complete (by omega) her_conn ⟨i, List.mem_range.mp hi⟩
  split_ifs at hek_item with htop
  · simp only [Bool.and_eq_true, beq_iff_eq] at htop
    exact absurd htop hne_top
  · exact not_isLambdaSoftGraph_of_checkNonSoftInt hek_item (hHsoft.of_iso eH)

private lemma graph5_22_check : checkProperSubgraphsNonSoft 5 (crs5Edges 21) 3 = true := by
  decide
private lemma graph6_73_check : checkProperSubgraphsNonSoft 6 (crs6Edges 72) 4 = true := by
  decide
private lemma graph6_93_check : checkProperSubgraphsNonSoft 6 (crs6Edges 92) 4 = true := by
  decide
private lemma graph6_70_check : checkProperSubgraphsNonSoft 6 (crs6Edges 69) 5 = true := by
  decide

/-- Appendix A graph `5.22` is minimal `3`-soft. -/
theorem isLambdaSoftMinimal_graph5_22 : IsLambdaSoftMinimal graph5_22 3 :=
  isLambdaSoftMinimal_of_check (by decide)
    (isLambdaSoftGraph_crsGraph5_of_exists 21 3 (by decide)) graph5_22_check

/-- Appendix A graph `6.73` is minimal `4`-soft. -/
theorem isLambdaSoftMinimal_graph6_73 : IsLambdaSoftMinimal graph6_73 4 :=
  isLambdaSoftMinimal_of_check (by decide)
    (isLambdaSoftGraph_crsGraph6_of_exists 72 4 (by decide)) graph6_73_check

/-- Appendix A graph `6.93` is minimal `4`-soft. -/
theorem isLambdaSoftMinimal_graph6_93 : IsLambdaSoftMinimal graph6_93 4 :=
  isLambdaSoftMinimal_of_check (by decide)
    (isLambdaSoftGraph_crsGraph6_of_exists 92 4 (by decide)) graph6_93_check

/-- Appendix A graph `6.70` is minimal `5`-soft. -/
theorem isLambdaSoftMinimal_graph6_70 : IsLambdaSoftMinimal graph6_70 5 :=
  isLambdaSoftMinimal_of_check (by decide)
    (isLambdaSoftGraph_crsGraph6_of_exists 69 5 (by decide)) graph6_70_check

end SubgraphMinimalityCheckers

end Papers.arxiv_2301_08369
