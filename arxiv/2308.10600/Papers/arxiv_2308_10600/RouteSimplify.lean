module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10600.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polygonal Route Simplification for RAC Drawings

Provides two structural simplification lemmas for polygonal routes in RAC drawings:
1. `exists_noCollinearBend_of_isSimple`: iteratively eliminates redundant `180°` collinear bends
   from any simple route while preserving endpoints, support, simplicity, and segment directions.
2. `exists_simple_shortcut_of_racRoute`: iteratively shortcuts orthogonal self-crossings in a
   polyline obtained from a straight-line RAC drawing of an edge subdivision to produce a simple
   route with no more bends.

## Main definitions

* `routeDropBend`: removes a single internal bend vertex from a polygonal route.

## Main results

* `exists_noCollinearBend_of_isSimple`: eliminates collinear `180°` bends from simple routes.
* `exists_simple_shortcut_of_racRoute`: shortcuts self-crossings in RAC subdivision routes.
-/

public section

namespace Papers.arxiv_2308_10600

open Cslib.Polygonal

/-- Delete an internal point `k` (index `k.val + 1`) from a route with `0 < p.bends`. -/
def routeDropBend (p : Route) (_hb : 0 < p.bends) (k : Fin p.bends) : Route where
  bends := p.bends - 1
  point := fun i =>
    p.point ⟨if i.val < k.val + 1 then i.val else i.val + 1, by
      have hi := i.isLt
      split_ifs <;> omega⟩

private theorem routeDropBend_point_lt (p : Route) (hb : 0 < p.bends) (k : Fin p.bends)
    (i : Fin ((routeDropBend p hb k).bends + 2)) (h : i.val < k.val + 1) :
    (routeDropBend p hb k).point i = p.point ⟨i.val, by
      have := i.isLt; simp [routeDropBend] at this; omega⟩ := by
  simp [routeDropBend, h]

private theorem routeDropBend_point_ge (p : Route) (hb : 0 < p.bends) (k : Fin p.bends)
    (i : Fin ((routeDropBend p hb k).bends + 2)) (h : k.val + 1 ≤ i.val) :
    (routeDropBend p hb k).point i = p.point ⟨i.val + 1, by
      have := i.isLt; simp [routeDropBend] at this; omega⟩ := by
  have hnot : ¬ (i.val < k.val + 1) := by omega
  simp [routeDropBend, hnot]

/-- Removing redundant `180°` bends from a simple route preserves endpoints, support, simplicity,
and segment directions while keeping bends a subset of the original bends. -/
theorem exists_noCollinearBend_of_isSimple (p : Route) (hp : p.IsSimple) :
    ∃ q : Route, q.bends ≤ p.bends ∧ q.start = p.start ∧ q.finish = p.finish ∧
      q.IsSimple ∧ NoCollinearBend q ∧ q.support = p.support ∧
      routeInterior q = routeInterior p ∧
      (∀ r : Fin q.bends, ∃ k : Fin p.bends, q.point r.succ.castSucc = p.point k.succ.castSucc) ∧
      ∀ (j : Fin q.segments) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 →
        (∀ k : Fin p.bends, q.eval j t ≠ p.point k.succ.castSucc) →
        ∃ (i : Fin p.segments) (s : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 ∧
          q.eval j t = p.eval i s ∧ cross2 (segVec q j) (segVec p i) = 0 := by
  classical
  suffices ∀ (n : ℕ) (p : Route), p.bends = n → p.IsSimple →
      ∃ q : Route, q.bends ≤ p.bends ∧ q.start = p.start ∧ q.finish = p.finish ∧
        q.IsSimple ∧ NoCollinearBend q ∧ q.support = p.support ∧
        routeInterior q = routeInterior p ∧
        (∀ r : Fin q.bends, ∃ k : Fin p.bends, q.point r.succ.castSucc = p.point k.succ.castSucc) ∧
        ∀ (j : Fin q.segments) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 →
          (∀ k : Fin p.bends, q.eval j t ≠ p.point k.succ.castSucc) →
          ∃ (i : Fin p.segments) (s : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 ∧
            q.eval j t = p.eval i s ∧ cross2 (segVec q j) (segVec p i) = 0 from
    this p.bends p rfl hp
  intro n
  induction n with
  | zero =>
    intro p hbn hp
    refine ⟨p, le_rfl, rfl, rfl, hp, (noCollinearBend_iff p).mpr (fun i => Fin.elim0 (hbn ▸ i)),
      rfl, rfl, fun r => ⟨r, rfl⟩, fun j t ht _ => ⟨j, t, ht, rfl, cross2_self _⟩⟩
  | succ m ih =>
    intro p hbn hp
    by_cases hnc : NoCollinearBend p
    · refine ⟨p, le_rfl, rfl, rfl, hp, hnc, rfl, rfl,
        fun r => ⟨r, rfl⟩, fun j t ht _ => ⟨j, t, ht, rfl, cross2_self _⟩⟩
    · rw [noCollinearBend_iff] at hnc
      push Not at hnc
      obtain ⟨k, hc, hd⟩ := hnc
      set a := p.point k.castSucc.castSucc
      set b := p.point k.succ.castSucc
      set c := p.point k.succ.succ
      have hab : b - a ≠ 0 := sub_ne_zero.mpr (hp.segment_ne k.castSucc).symm
      obtain ⟨lam, hlam⟩ := exists_smul_eq_of_cross2_eq_zero hab hc
      have hlam_pos : 0 < lam := by
        rw [hlam, dot2_smul_right] at hd
        exact pos_of_mul_pos_left hd (dot2_self_pos hab).le
      have hac : c - a = (1 + lam) • (b - a) := by
        have h1 : c - a = (b - a) + (c - b) := by ring
        rw [h1, hlam, Complex.real_smul, Complex.real_smul]; push_cast; ring
      have h1lam : 0 < 1 + lam := by linarith
      set θ : ℝ := 1 / (1 + lam)
      have hθ0 : 0 < θ := by positivity
      have hθ1 : θ < 1 := by rw [div_lt_one h1lam]; linarith
      have hb_eq : segPt a c θ = b := by
        rw [segPt_eq, hac, Complex.real_smul, Complex.real_smul]
        have hne' : (1 : ℂ) + (lam : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_add]
          exact Complex.ofReal_ne_zero.mpr h1lam.ne'
        push_cast [θ]; field_simp [hne']; ring
      let p' : Route := routeDropBend p (by omega) k
      have hp'_bends : p'.bends = m := by simp [p', routeDropBend, hbn]
      have hp'_start : p'.start = p.start := by simp [p', routeDropBend, Route.start]
      have hp'_finish : p'.finish = p.finish := by
        simp only [p', routeDropBend, Route.finish, Route.segments, Fin.last]
        congr 1; ext; dsimp; split_ifs <;> omega
      have hp'_bends_sub : ∀ r : Fin p'.bends,
          ∃ k' : Fin p.bends, p'.point r.succ.castSucc = p.point k'.succ.castSucc := by
        intro r
        by_cases hlt : r.val < k.val
        · refine ⟨⟨r.val, by omega⟩, ?_⟩
          rw [routeDropBend_point_lt p _ k _ (by simp; omega)]; rfl
        · refine ⟨⟨r.val + 1, by have := r.isLt; simp only [p', routeDropBend] at this; omega⟩, ?_⟩
          rw [routeDropBend_point_ge p _ k _ (by simp; omega)]; rfl
      have heval_p' : ∀ (j : Fin p'.segments) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
          (j.val < k.val → p'.eval j t = p.eval ⟨j.val, by
            have := j.isLt; simp [p', routeDropBend, Route.segments] at this ⊢; omega⟩ t) ∧
          (j.val = k.val →
            (t ≤ θ → p'.eval j t = p.eval k.castSucc (t / θ)) ∧
            (θ ≤ t → p'.eval j t = p.eval k.succ ((t - θ) / (1 - θ)))) ∧
          (k.val < j.val → p'.eval j t = p.eval ⟨j.val + 1, by
            have := j.isLt; simp [p', routeDropBend, Route.segments] at this ⊢; omega⟩ t) := by
        intro j t _
        refine ⟨fun hlt => ?_, fun heq => ⟨fun _ => ?_, fun _ => ?_⟩, fun hgt => ?_⟩
        · have h0 : p'.point j.castSucc = p.point (⟨j.val, by
              have := j.isLt; simp [p', routeDropBend, Route.segments] at this ⊢; omega⟩ :
              Fin p.segments).castSucc := by
            rw [routeDropBend_point_lt p _ k _ (by simp; omega)]; rfl
          have h1 : p'.point j.succ = p.point (⟨j.val, by
              have := j.isLt; simp [p', routeDropBend, Route.segments] at this ⊢; omega⟩ :
              Fin p.segments).succ := by
            rw [routeDropBend_point_lt p _ k _ (by simp; omega)]; rfl
          rw [Route.eval, Route.eval, h0, h1]
        · have hj0 : p'.point j.castSucc = a := by
            rw [routeDropBend_point_lt p _ k _ (by simp; omega)]; congr 1; ext; simp [heq]
          have hj1 : p'.point j.succ = c := by
            rw [routeDropBend_point_ge p _ k _ (by simp; omega)]; congr 1; ext; simp [heq]
          rw [Route.eval, hj0, hj1, Route.eval, ← segPt_eq_lineMap, ← segPt_eq_lineMap]
          change segPt a c t = segPt a b (t / θ)
          rw [segPt_eq, segPt_eq, hac]
          simp only [Complex.real_smul]
          have hne' : (1 : ℂ) + (lam : ℂ) ≠ 0 := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_add]
            exact Complex.ofReal_ne_zero.mpr h1lam.ne'
          push_cast [θ]; field_simp [hne']
        · have hj0 : p'.point j.castSucc = a := by
            rw [routeDropBend_point_lt p _ k _ (by simp; omega)]; congr 1; ext; simp [heq]
          have hj1 : p'.point j.succ = c := by
            rw [routeDropBend_point_ge p _ k _ (by simp; omega)]; congr 1; ext; simp [heq]
          rw [Route.eval, hj0, hj1, Route.eval, ← segPt_eq_lineMap, ← segPt_eq_lineMap]
          change segPt a c t = segPt b c ((t - θ) / (1 - θ))
          rw [segPt_eq, segPt_eq, hlam, ← hb_eq, segPt_eq, hac]
          simp only [Complex.real_smul]
          have hne1 : (1 : ℂ) + (lam : ℂ) ≠ 0 := by
            rw [← Complex.ofReal_one, ← Complex.ofReal_add]
            exact Complex.ofReal_ne_zero.mpr h1lam.ne'
          have hne2 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
          push_cast [θ]; field_simp [hne1, hne2]; ring
        · have h0 : p'.point j.castSucc = p.point (⟨j.val + 1, by
              have := j.isLt; simp [p', routeDropBend, Route.segments] at this ⊢; omega⟩ :
              Fin p.segments).castSucc := by
            rw [routeDropBend_point_ge p _ k _ (by simp; omega)]; rfl
          have h1 : p'.point j.succ = p.point (⟨j.val + 1, by
              have := j.isLt; simp [p', routeDropBend, Route.segments] at this ⊢; omega⟩ :
              Fin p.segments).succ := by
            rw [routeDropBend_point_ge p _ k _ (by simp; omega)]; rfl
          rw [Route.eval, Route.eval, h0, h1]
      let φ : ℝ → ℝ := fun x =>
        if x ≤ k.val then x
        else if x ≤ (k.val : ℝ) + θ then (k.val : ℝ) + (x - k.val) / θ
        else if x ≤ (k.val : ℝ) + 1 then (k.val : ℝ) + 1 + (x - (k.val : ℝ) - θ) / (1 - θ)
        else x + 1
      have hmap : ∀ (j : Fin p'.segments) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
          ∃ (i : Fin p.segments) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 ∧ p'.eval j t = p.eval i s ∧
            p.position i s = φ ((j.val : ℝ) + t) := by
        intro j t ht
        rcases lt_trichotomy j.val k.val with hlt | heq | hgt
        · refine ⟨⟨j.val, by
            have := j.isLt; simp [p', routeDropBend, Route.segments] at this ⊢; omega⟩,
            t, ht, (heval_p' j t ht).1 hlt, ?_⟩
          have hle : (j.val : ℝ) + t ≤ k.val := by
            have : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast (show j.val + 1 ≤ k.val by omega)
            linarith [ht.2]
          simp [Route.position, φ, hle]
        · by_cases htθ : t ≤ θ
          · refine ⟨k.castSucc, t / θ, ⟨div_nonneg ht.1 hθ0.le, (div_le_one hθ0).mpr htθ⟩,
              (heval_p' j t ht).2.1 heq |>.1 htθ, ?_⟩
            by_cases ht0 : t = 0
            · subst ht0; simp [Route.position, φ, heq]
            · have hgt0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              have h1 : ¬ ((k.val : ℝ) + t ≤ k.val) := by linarith
              have h2 : (k.val : ℝ) + t ≤ (k.val : ℝ) + θ := by linarith
              simp only [Route.position, φ, heq, h1, h2, ↓reduceIte, Fin.val_castSucc]; ring
          · push Not at htθ
            refine ⟨k.succ, (t - θ) / (1 - θ),
              ⟨div_nonneg (by linarith) (by linarith),
                (div_le_one (by linarith)).mpr (by linarith [ht.2])⟩,
              (heval_p' j t ht).2.1 heq |>.2 htθ.le, ?_⟩
            have h1 : ¬ ((k.val : ℝ) + t ≤ k.val) := by linarith
            have h2 : ¬ ((k.val : ℝ) + t ≤ (k.val : ℝ) + θ) := by linarith
            have h3 : (k.val : ℝ) + t ≤ (k.val : ℝ) + 1 := by linarith [ht.2]
            simp only [Route.position, φ, heq, h1, h2, h3, ↓reduceIte, Fin.val_succ]
            push_cast; ring
        · refine ⟨⟨j.val + 1, by
            have := j.isLt; simp [p', routeDropBend, Route.segments] at this ⊢; omega⟩,
            t, ht, (heval_p' j t ht).2.2 hgt, ?_⟩
          by_cases hjt : j.val = k.val + 1 ∧ t = 0
          · rcases hjt with ⟨hjeq, rfl⟩
            have h1 : ¬ (((k.val + 1 : ℕ) : ℝ) + 0 ≤ k.val) := by push_cast; linarith
            have h2 : ¬ (((k.val + 1 : ℕ) : ℝ) + 0 ≤ (k.val : ℝ) + θ) := by push_cast; linarith
            have h3 : ((k.val + 1 : ℕ) : ℝ) + 0 ≤ (k.val : ℝ) + 1 := by push_cast; linarith
            simp only [Route.position, φ, hjeq, h1, h2, h3, ↓reduceIte]
            have hne1 : 1 - θ ≠ 0 := by linarith
            push_cast; field_simp [hne1]; ring
          · have hbig : (k.val : ℝ) + 1 < (j.val : ℝ) + t := by
              by_cases hj1 : j.val = k.val + 1
              · have htpos : 0 < t := lt_of_le_of_ne ht.1 (fun h => hjt ⟨hj1, h.symm⟩)
                rw [hj1]; push_cast; linarith
              · have : (k.val : ℝ) + 2 ≤ j.val := by
                  exact_mod_cast (show k.val + 2 ≤ j.val by omega)
                linarith [ht.1]
            have h1 : ¬ ((j.val : ℝ) + t ≤ k.val) := by linarith
            have h2 : ¬ ((j.val : ℝ) + t ≤ (k.val : ℝ) + θ) := by linarith
            have h3 : ¬ ((j.val : ℝ) + t ≤ (k.val : ℝ) + 1) := by linarith
            simp only [Route.position, φ, h1, h2, h3, ↓reduceIte]
            push_cast; ring
      have hφ_strict : StrictMono φ := by
        intro x y hxy
        have h1 : ∀ z : ℝ, z ≤ k.val → φ z ≤ k.val := fun z hz => by simp [φ, hz]
        have h2 : ∀ z : ℝ, (k.val : ℝ) < z → z ≤ (k.val : ℝ) + θ →
            (k.val : ℝ) < φ z ∧ φ z ≤ (k.val : ℝ) + 1 := fun z hz1 hz2 => by
          have hn1 : ¬ (z ≤ k.val) := by linarith
          simp only [φ, hn1, hz2, ↓reduceIte]
          exact ⟨by linarith [div_pos (sub_pos.mpr hz1) hθ0],
            by linarith [(div_le_one hθ0).mpr (by linarith : z - k.val ≤ θ)]⟩
        have h3 : ∀ z : ℝ, (k.val : ℝ) + θ < z → z ≤ (k.val : ℝ) + 1 →
            (k.val : ℝ) + 1 < φ z ∧ φ z ≤ (k.val : ℝ) + 2 := fun z hz1 hz2 => by
          have hn1 : ¬ (z ≤ k.val) := by linarith
          have hn2 : ¬ (z ≤ (k.val : ℝ) + θ) := by linarith
          simp only [φ, hn1, hn2, hz2, ↓reduceIte]
          have hdp : 0 < (z - (k.val : ℝ) - θ) / (1 - θ) :=
            div_pos (by linarith) (sub_pos.mpr hθ1)
          exact ⟨by linarith,
            by linarith [(div_le_one (sub_pos.mpr hθ1)).mpr (by linarith : z - k.val - θ ≤ 1 - θ)]⟩
        have h4 : ∀ z : ℝ, (k.val : ℝ) + 1 < z → (k.val : ℝ) + 2 < φ z := fun z hz => by
          have hn1 : ¬ (z ≤ k.val) := by linarith
          have hn2 : ¬ (z ≤ (k.val : ℝ) + θ) := by linarith
          have hn3 : ¬ (z ≤ (k.val : ℝ) + 1) := by linarith
          simp only [φ, hn1, hn2, hn3, ↓reduceIte]; linarith
        by_cases hx1 : x ≤ k.val
        · by_cases hy1 : y ≤ k.val
          · simp [φ, hx1, hy1, hxy]
          · push Not at hy1
            by_cases hy2 : y ≤ (k.val : ℝ) + θ
            · linarith [h1 x hx1, (h2 y hy1 hy2).1]
            · push Not at hy2
              by_cases hy3 : y ≤ (k.val : ℝ) + 1
              · linarith [h1 x hx1, (h3 y hy2 hy3).1]
              · push Not at hy3; linarith [h1 x hx1, h4 y hy3]
        · push Not at hx1
          by_cases hx2 : x ≤ (k.val : ℝ) + θ
          · by_cases hy2 : y ≤ (k.val : ℝ) + θ
            · have hy1 : ¬ (y ≤ k.val) := by linarith
              have hx1' : ¬ (x ≤ k.val) := by linarith
              simp only [φ, hx1', hy1, hx2, hy2, ↓reduceIte]
              have := div_lt_div_of_pos_right (show x - k.val < y - k.val by linarith) hθ0
              linarith
            · push Not at hy2
              by_cases hy3 : y ≤ (k.val : ℝ) + 1
              · linarith [(h2 x hx1 hx2).2, (h3 y hy2 hy3).1]
              · push Not at hy3; linarith [(h2 x hx1 hx2).2, h4 y hy3]
          · push Not at hx2
            by_cases hx3 : x ≤ (k.val : ℝ) + 1
            · by_cases hy3 : y ≤ (k.val : ℝ) + 1
              · have hx1' : ¬ (x ≤ k.val) := by linarith
                have hx2' : ¬ (x ≤ (k.val : ℝ) + θ) := by linarith
                have hy1' : ¬ (y ≤ k.val) := by linarith
                have hy2' : ¬ (y ≤ (k.val : ℝ) + θ) := by linarith
                simp only [φ, hx1', hx2', hy1', hy2', hx3, hy3, ↓reduceIte]
                have := div_lt_div_of_pos_right
                  (show x - k.val - θ < y - k.val - θ by linarith) (sub_pos.mpr hθ1)
                linarith
              · push Not at hy3; linarith [(h3 x hx2 hx3).2, h4 y hy3]
            · push Not at hx3
              have hx1' : ¬ (x ≤ k.val) := by linarith
              have hx2' : ¬ (x ≤ (k.val : ℝ) + θ) := by linarith
              have hx3' : ¬ (x ≤ (k.val : ℝ) + 1) := by linarith
              have hy1' : ¬ (y ≤ k.val) := by linarith
              have hy2' : ¬ (y ≤ (k.val : ℝ) + θ) := by linarith
              have hy3' : ¬ (y ≤ (k.val : ℝ) + 1) := by linarith
              simp only [φ, hx1', hx2', hx3', hy1', hy2', hy3', ↓reduceIte]; linarith
      have hφ_zero : φ 0 = 0 := by simp [φ]
      have hφ_end : φ (p'.segments : ℝ) = (p.segments : ℝ) := by
        have hklt : k.val < p.bends := k.isLt
        have hseg : p'.segments = m + 1 := by simp [Route.segments, hp'_bends]
        have hpseg : p.segments = m + 2 := by simp [Route.segments, hbn]
        have hbig : k.val + 1 < p'.segments ∨ k.val = m := by omega
        rcases hbig with hgt | hkm
        · have hgt' : (k.val : ℝ) + 1 < (p'.segments : ℝ) := by exact_mod_cast hgt
          have h1 : ¬ ((p'.segments : ℝ) ≤ k.val) := by linarith
          have h2 : ¬ ((p'.segments : ℝ) ≤ (k.val : ℝ) + θ) := by linarith
          have h3 : ¬ ((p'.segments : ℝ) ≤ (k.val : ℝ) + 1) := by linarith
          simp only [φ, h1, h2, h3, ↓reduceIte]
          rw [hseg, hpseg]; push_cast; ring
        · have h1 : ¬ ((p'.segments : ℝ) ≤ k.val) := by rw [hseg, hkm]; push_cast; linarith
          have h2 : ¬ ((p'.segments : ℝ) ≤ (k.val : ℝ) + θ) := by
            rw [hseg, hkm]; push_cast; linarith
          have h3 : (p'.segments : ℝ) ≤ (k.val : ℝ) + 1 := by rw [hseg, hkm]; push_cast; linarith
          simp only [φ, h1, h2, h3, ↓reduceIte]
          rw [hseg, hpseg, hkm]
          have hne1 : 1 - θ ≠ 0 := by linarith
          push_cast; field_simp [hne1]; ring
      have hp'_simple : p'.IsSimple := by
        intro j₁ j₂ t₁ t₂ ht₁ ht₂ heq
        obtain ⟨i₁, s₁, hs₁, he₁, hpos₁⟩ := hmap j₁ t₁ ht₁
        obtain ⟨i₂, s₂, hs₂, he₂, hpos₂⟩ := hmap j₂ t₂ ht₂
        rcases hp i₁ i₂ s₁ s₂ hs₁ hs₂ (he₁.symm.trans (heq.trans he₂)) with
          hpos | ⟨h0, h1⟩ | ⟨h1, h0⟩
        · left
          apply hφ_strict.injective
          simp only [Route.position]
          rw [← hpos₁, ← hpos₂, hpos]
        · right; left
          constructor
          · apply hφ_strict.injective
            simp only [Route.AtEnd, Route.position, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
            rw [hφ_zero, ← hpos₁]; exact h0
          · apply hφ_strict.injective
            simp only [Route.AtEnd, Route.position, ↓reduceIte] at h1 ⊢
            rw [hφ_end, ← hpos₂]; exact h1
        · right; right
          constructor
          · apply hφ_strict.injective
            simp only [Route.AtEnd, Route.position, ↓reduceIte] at h1 ⊢
            rw [hφ_end, ← hpos₁]; exact h1
          · apply hφ_strict.injective
            simp only [Route.AtEnd, Route.position, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
            rw [hφ_zero, ← hpos₂]; exact h0
      have hp'_supp : p'.support = p.support := by
        ext z
        rw [p'.mem_support_iff, p.mem_support_iff]
        constructor
        · rintro ⟨j, t, ht, rfl⟩
          obtain ⟨i, s, hs, he, _⟩ := hmap j t ht
          exact ⟨i, s, hs, he.symm⟩
        · rintro ⟨i, s, hs, rfl⟩
          rcases lt_trichotomy i.val k.val with hlt | heq | hgt
          · let j : Fin p'.segments :=
              ⟨i.val, by simp [Route.segments, hp'_bends]; have := k.isLt; omega⟩
            exact ⟨j, s, hs, (heval_p' j s hs).1 hlt⟩
          · let j : Fin p'.segments :=
              ⟨k.val, by simp [Route.segments, hp'_bends]; have := k.isLt; omega⟩
            refine ⟨j, s * θ,
              ⟨mul_nonneg hs.1 hθ0.le, (mul_le_of_le_one_left hθ0.le hs.2).trans hθ1.le⟩, ?_⟩
            have h1 := (heval_p' j (s * θ) ⟨mul_nonneg hs.1 hθ0.le,
              (mul_le_of_le_one_left hθ0.le hs.2).trans hθ1.le⟩).2.1 rfl |>.1
                (mul_le_of_le_one_left hθ0.le hs.2)
            rw [mul_div_cancel_right₀ s hθ0.ne'] at h1
            have hi : i = k.castSucc := Fin.ext heq
            rw [hi]; exact h1
          · by_cases hi1 : i.val = k.val + 1
            · let j : Fin p'.segments :=
                ⟨k.val, by simp [Route.segments, hp'_bends]; have := k.isLt; omega⟩
              let t := θ + s * (1 - θ)
              have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
              refine ⟨j, t, ht, ?_⟩
              have h1 := (heval_p' j t ht).2.1 rfl |>.2 (by dsimp [t]; nlinarith [hs.1])
              have hsimp : (t - θ) / (1 - θ) = s := by
                dsimp [t]; rw [add_sub_cancel_left, mul_div_cancel_right₀ s (by linarith)]
              rw [hsimp] at h1
              have hi : i = k.succ := Fin.ext hi1
              rw [hi]; exact h1
            · let j : Fin p'.segments := ⟨i.val - 1, by
                have := i.isLt; simp [Route.segments, hbn] at this
                simp [Route.segments, hp'_bends]; omega⟩
              have hjk : k.val < j.val := by dsimp [j]; omega
              have h1 := (heval_p' j s hs).2.2 hjk
              refine ⟨j, s, hs, ?_⟩
              convert h1 using 2; ext; simp [j]; omega
      have hstep_open : ∀ (j' : Fin p'.segments) (t' : ℝ), t' ∈ Set.Ioo (0 : ℝ) 1 →
          p'.eval j' t' ≠ b →
          ∃ (i : Fin p.segments) (s : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 ∧
            p'.eval j' t' = p.eval i s ∧ cross2 (segVec p' j') (segVec p i) = 0 := by
        intro j' t' ht' hneb
        have ht'_cc : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨ht'.1.le, ht'.2.le⟩
        rcases lt_trichotomy j'.val k.val with hlt | heq | hgt
        · let i : Fin p.segments :=
            ⟨j'.val, by have := j'.isLt; simp [Route.segments, hp'_bends, hbn] at this ⊢; omega⟩
          refine ⟨i, t', ht', (heval_p' j' t' ht'_cc).1 hlt, ?_⟩
          have hvec : segVec p' j' = segVec p i := by
            rw [segVec_eq, segVec_eq]
            have h0 : p'.point j'.castSucc = p.point i.castSucc := by
              rw [routeDropBend_point_lt p _ k _ (by simp; omega)]; rfl
            have h1 : p'.point j'.succ = p.point i.succ := by
              rw [routeDropBend_point_lt p _ k _ (by simp; omega)]; rfl
            rw [h0, h1]
          rw [hvec, cross2_self]
        · have hj0 : p'.point j'.castSucc = a := by
            rw [routeDropBend_point_lt p _ k _ (by simp; omega)]; congr 1; ext; simp [heq]
          have hj1 : p'.point j'.succ = c := by
            rw [routeDropBend_point_ge p _ k _ (by simp; omega)]; congr 1; ext; simp [heq]
          have hvec_p' : segVec p' j' = c - a := by rw [segVec_eq, hj0, hj1]
          have htne : t' ≠ θ := by
            intro hteq
            apply hneb
            rw [hteq, Route.eval, hj0, hj1, ← segPt_eq_lineMap]
            exact hb_eq
          rcases lt_or_gt_of_ne htne with hltθ | hgtθ
          · refine ⟨k.castSucc, t' / θ,
              ⟨div_pos ht'.1 hθ0, (div_lt_one hθ0).mpr hltθ⟩,
              (heval_p' j' t' ht'_cc).2.1 heq |>.1 hltθ.le, ?_⟩
            rw [hvec_p', hac, segVec_eq]
            change cross2 ((1 + lam) • (b - a)) (b - a) = 0
            rw [cross2_smul_left, cross2_self, mul_zero]
          · refine ⟨k.succ, (t' - θ) / (1 - θ),
              ⟨div_pos (by linarith) (by linarith),
                (div_lt_one (by linarith)).mpr (by linarith [ht'.2])⟩,
              (heval_p' j' t' ht'_cc).2.1 heq |>.2 hgtθ.le, ?_⟩
            rw [hvec_p', hac, segVec_eq]
            change cross2 ((1 + lam) • (b - a)) (c - b) = 0
            rw [hlam, cross2_smul_left, cross2_smul_right, cross2_self, mul_zero, mul_zero]
        · let i : Fin p.segments :=
            ⟨j'.val + 1, by have := j'.isLt; simp [Route.segments, hp'_bends, hbn] at this ⊢; omega⟩
          refine ⟨i, t', ht', (heval_p' j' t' ht'_cc).2.2 hgt, ?_⟩
          have hvec : segVec p' j' = segVec p i := by
            rw [segVec_eq, segVec_eq]
            have h0 : p'.point j'.castSucc = p.point i.castSucc := by
              rw [routeDropBend_point_ge p _ k _ (by simp; omega)]; rfl
            have h1 : p'.point j'.succ = p.point i.succ := by
              rw [routeDropBend_point_ge p _ k _ (by simp; omega)]; rfl
            rw [h0, h1]
          rw [hvec, cross2_self]
      obtain ⟨q, hqb, hqs, hqf, hqsim, hqnc, hqsupp, _, hqbends, hqopen⟩ :=
        ih p' hp'_bends hp'_simple
      refine ⟨q, hqb.trans (by omega), hqs.trans hp'_start, hqf.trans hp'_finish,
        hqsim, hqnc, hqsupp.trans hp'_supp, ?_, ?_, ?_⟩
      · rw [routeInterior_eq_support_diff hqsim, routeInterior_eq_support_diff hp,
          hqsupp, hp'_supp, hqs, hqf, hp'_start, hp'_finish]
      · intro r
        obtain ⟨r', hr'⟩ := hqbends r
        obtain ⟨k', hk'⟩ := hp'_bends_sub r'
        exact ⟨k', hr'.trans hk'⟩
      · intro j t ht hnotb
        have hnotb' : ∀ r : Fin p'.bends, q.eval j t ≠ p'.point r.succ.castSucc := by
          intro r
          obtain ⟨k', hk'⟩ := hp'_bends_sub r
          rw [hk']; exact hnotb k'
        obtain ⟨j', t', ht', hqev, hqcr⟩ := hqopen j t ht hnotb'
        have hneb : p'.eval j' t' ≠ b := by rw [← hqev]; exact hnotb k
        obtain ⟨i, s, hs, hp'ev, hp'cr⟩ := hstep_open j' t' ht' hneb
        have hvne : segVec p' j' ≠ 0 := by
          rw [segVec_eq]; exact sub_ne_zero.mpr (hp'_simple.segment_ne j').symm
        exact ⟨i, s, hs, hqev.trans hp'ev, cross2_eq_zero_trans hvne hqcr hp'cr⟩

/-- Shortcut a route whose segments satisfy straight-line RAC invariants (distinct vertices,
no vertex on any open segment, and any self-crossing between distinct segments is orthogonal) to
a simple route with no more bends whose bends are either original bends or orthogonal self-crossings
and whose open segments lie inside original open segments with parallel directions. -/
theorem exists_simple_shortcut_of_racRoute (r : Route)
    (h_pt_inj : Function.Injective r.point)
    (h_pt_not_open : ∀ (i : Fin r.segments) (k : Fin (r.bends + 2)),
      ¬ OnOpenSeg (r.point i.castSucc) (r.point i.succ) (r.point k))
    (h_self_rac : ∀ (i j : Fin r.segments), i ≠ j →
      SegProperCrosses (r.point i.castSucc) (r.point i.succ) (r.point j.castSucc) (r.point j.succ) →
      Orthogonal (segVec r i) (segVec r j)) :
    ∃ q : Route, q.bends ≤ r.bends ∧ q.start = r.start ∧ q.finish = r.finish ∧
      q.IsSimple ∧
      (∀ m : Fin q.bends,
        (∃ k : Fin r.bends, q.point m.succ.castSucc = r.point k.succ.castSucc) ∨
        (∃ (i₁ i₂ : Fin r.segments), i₁ ≠ i₂ ∧
          OnOpenSeg (r.point i₁.castSucc) (r.point i₁.succ) (q.point m.succ.castSucc) ∧
          OnOpenSeg (r.point i₂.castSucc) (r.point i₂.succ) (q.point m.succ.castSucc) ∧
          Orthogonal (segVec r i₁) (segVec r i₂))) ∧
      (∀ (j : Fin q.segments) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 →
        ∃ (i : Fin r.segments) (s : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 ∧
          q.eval j t = r.eval i s ∧ cross2 (segVec q j) (segVec r i) = 0) := by
  classical
  suffices ∀ n : ℕ, ∀ r : Route, r.bends ≤ n →
      Function.Injective r.point →
      (∀ (i : Fin r.segments) (k : Fin (r.bends + 2)),
        ¬ OnOpenSeg (r.point i.castSucc) (r.point i.succ) (r.point k)) →
      (∀ (i j : Fin r.segments), i ≠ j →
        SegProperCrosses (r.point i.castSucc) (r.point i.succ)
          (r.point j.castSucc) (r.point j.succ) →
        Orthogonal (segVec r i) (segVec r j)) →
      ∃ q : Route, q.bends ≤ r.bends ∧ q.start = r.start ∧ q.finish = r.finish ∧
        q.IsSimple ∧
        (∀ m : Fin q.bends,
          (∃ k : Fin r.bends, q.point m.succ.castSucc = r.point k.succ.castSucc) ∨
          (∃ (i₁ i₂ : Fin r.segments), i₁ ≠ i₂ ∧
            OnOpenSeg (r.point i₁.castSucc) (r.point i₁.succ) (q.point m.succ.castSucc) ∧
            OnOpenSeg (r.point i₂.castSucc) (r.point i₂.succ) (q.point m.succ.castSucc) ∧
            Orthogonal (segVec r i₁) (segVec r i₂))) ∧
        (∀ (j : Fin q.segments) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 →
          ∃ (i : Fin r.segments) (s : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 ∧
            q.eval j t = r.eval i s ∧ cross2 (segVec q j) (segVec r i) = 0) from
    this r.bends r le_rfl h_pt_inj h_pt_not_open h_self_rac
  intro n
  induction n with
  | zero =>
    intro r hr h_pt_inj _ _
    have hb0 : r.bends = 0 := Nat.eq_zero_of_le_zero hr
    have hsim : r.IsSimple := by
      intro i₁ i₂ t₁ t₂ _ _ heq
      have hi1 : i₁ = ⟨0, by simp [Route.segments, hb0]⟩ := by
        have hlt : i₁.val < 1 := by simpa [Route.segments, hb0] using i₁.isLt
        exact Fin.ext (by change i₁.val = 0; omega)
      have hi2 : i₂ = ⟨0, by simp [Route.segments, hb0]⟩ := by
        have hlt : i₂.val < 1 := by simpa [Route.segments, hb0] using i₂.isLt
        exact Fin.ext (by change i₂.val = 0; omega)
      subst hi1; subst hi2
      have hne : r.point (⟨0, by simp [Route.segments, hb0]⟩ : Fin r.segments).castSucc ≠
          r.point (⟨0, by simp [Route.segments, hb0]⟩ : Fin r.segments).succ :=
        fun h => absurd (h_pt_inj h) (by simp)
      left
      have ht : t₁ = t₂ := AffineMap.lineMap_injective ℝ hne heq
      rw [ht]
    exact ⟨r, le_rfl, rfl, rfl, hsim, fun m => Or.inl ⟨m, rfl⟩,
      fun j t ht => ⟨j, t, ht, rfl, cross2_self _⟩⟩
  | succ m ih =>
    intro r hr h_pt_inj h_pt_not_open h_self_rac
    have hseg_ne : ∀ i : Fin r.segments, r.point i.castSucc ≠ r.point i.succ := fun i h =>
      absurd (h_pt_inj h) (by simp [Fin.ext_iff])
    by_cases hcross : ∃ (i j : Fin r.segments), i.val < j.val ∧
        SegProperCrosses (r.point i.castSucc) (r.point i.succ)
          (r.point j.castSucc) (r.point j.succ)
    · obtain ⟨i, j, hij, hcross_ij⟩ := hcross
      obtain ⟨s₀, hs₀, t₀, ht₀, hpeq⟩ := (segProperCrosses_iff _ _ _ _).mp hcross_ij
      set p : ℂ := segPt (r.point i.castSucc) (r.point i.succ) s₀
      have hne_ij : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hij
      have horth_ij : Orthogonal (segVec r i) (segVec r j) := h_self_rac i j hne_ij hcross_ij
      have hij2 : i.val + 2 ≤ j.val := by
        by_contra hlt
        have hjeq : j.val = i.val + 1 := by omega
        have hsh : r.point j.castSucc = r.point i.succ := by
          congr 1; ext; simp [hjeq]
        have hpeq' : r.point i.succ + (-(1 - s₀)) • segVec r i =
            r.point i.succ + t₀ • segVec r j := by
          have h1 : p = r.point i.succ + (-(1 - s₀)) • segVec r i := by
            simp only [p, segPt_eq, segVec_eq, Complex.real_smul]; push_cast; ring
          have h2 : segPt (r.point j.castSucc) (r.point j.succ) t₀ =
              r.point i.succ + t₀ • segVec r j := by
            rw [segPt_eq, hsh, segVec_eq, hsh]
          exact h1.symm.trans (hpeq.trans h2)
        have hvec : (-(1 - s₀)) • segVec r i = t₀ • segVec r j := add_left_cancel hpeq'
        have h0 : dot2 ((-(1 - s₀)) • segVec r i) (segVec r i) = 0 := by
          rw [hvec, dot2_smul_left, dot2_comm, (orthogonal_iff _ _).mp horth_ij, mul_zero]
        rw [dot2_smul_left] at h0
        have hvne : segVec r i ≠ 0 := by rw [segVec_eq]; exact sub_ne_zero.mpr (hseg_ne i).symm
        have hpos : 0 < (1 - s₀) * dot2 (segVec r i) (segVec r i) :=
          mul_pos (by linarith [hs₀.2]) (dot2_self_pos hvne)
        linarith
      have hjb : j.val ≤ r.bends := by
        have := j.isLt; simp [Route.segments] at this; omega
      let d : ℕ := j.val - i.val - 1
      have hd1 : 1 ≤ d := by dsimp [d]; omega
      have hdb : d ≤ r.bends := by dsimp [d]; omega
      let r' : Route :=
        { bends := r.bends - d
          point := fun k =>
            if h1 : k.val ≤ i.val then r.point ⟨k.val, by omega⟩
            else if h2 : k.val = i.val + 1 then p
            else r.point ⟨k.val + d, by omega⟩ }
      have hr'_bends : r'.bends ≤ m := by simp only [r']; omega
      have hr'_start : r'.start = r.start := by simp [r', Route.start]
      have hr'_finish : r'.finish = r.finish := by
        simp only [r', Route.finish, Route.segments, Fin.last]
        have h1 : ¬ (r.bends - d + 1 ≤ i.val) := by dsimp [d]; omega
        have h2 : ¬ (r.bends - d + 1 = i.val + 1) := by dsimp [d]; omega
        simp only [h1, h2, ↓reduceDIte]
        congr 1; ext; dsimp [d]; omega
      let segMap : Fin r'.segments → Fin r.segments := fun a =>
        if hle : a.val ≤ i.val then ⟨a.val, by
          have := i.isLt; simp [Route.segments] at this ⊢; omega⟩
        else if a.val = i.val + 1 then j
        else ⟨a.val + d, by
          have := a.isLt; simp only [Route.segments, r'] at this; simp [Route.segments]; omega⟩
      have hsegMap_inj : Function.Injective segMap := by
        intro a₁ a₂ h
        dsimp only [segMap] at h
        split_ifs at h with h1 h2 h3 h4 h5 h6
        · exact Fin.ext (by simpa [Fin.ext_iff] using h)
        · have : a₁.val = j.val := by simpa [Fin.ext_iff] using h
          omega
        · have : a₁.val = a₂.val + d := by simpa [Fin.ext_iff] using h
          omega
        · have : j.val = a₂.val := by simpa [Fin.ext_iff] using h
          omega
        · exact Fin.ext (by omega)
        · have : j.val = a₂.val + d := by simpa [Fin.ext_iff] using h
          dsimp [d] at this; omega
        · have : a₁.val + d = a₂.val := by simpa [Fin.ext_iff] using h
          omega
        · have : a₁.val + d = j.val := by simpa [Fin.ext_iff] using h
          dsimp [d] at this; omega
        · have : a₁.val + d = a₂.val + d := by simpa [Fin.ext_iff] using h
          exact Fin.ext (by omega)
      have hseg_sub : ∀ (a : Fin r'.segments) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 →
          ∃ s ∈ Set.Ioo (0 : ℝ) 1,
            r'.eval a t = r.eval (segMap a) s ∧
            cross2 (segVec r' a) (segVec r (segMap a)) = 0 := by
        intro a t ht
        by_cases ha1 : a.val < i.val
        · have hsm : segMap a = ⟨a.val, by simp [Route.segments]; omega⟩ := by
            simp [segMap, ha1.le]
          have h0 : r'.point a.castSucc = r.point (segMap a).castSucc := by
            simp only [r', hsm, Fin.val_castSucc, ha1.le, ↓reduceDIte]; rfl
          have h1 : r'.point a.succ = r.point (segMap a).succ := by
            have hle : a.val + 1 ≤ i.val := by omega
            simp only [r', hsm, Fin.val_succ, hle, ↓reduceDIte]; rfl
          refine ⟨t, ht, by rw [Route.eval, Route.eval, h0, h1], ?_⟩
          rw [segVec_eq, segVec_eq, h0, h1, cross2_self]
        · by_cases ha2 : a.val = i.val
          · have hsm : segMap a = i := by ext; simp [segMap, ha2]
            have h0 : r'.point a.castSucc = r.point i.castSucc := by
              have hle : a.val ≤ i.val := ha2.le
              simp only [r', Fin.val_castSucc, hle, ↓reduceDIte]; congr 1; ext; simp [ha2]
            have h1 : r'.point a.succ = p := by
              simp only [r']
              have he : a.val + 1 = i.val + 1 := by omega
              simp [he]
            refine ⟨t * s₀, ⟨mul_pos ht.1 hs₀.1, by nlinarith [ht.2, hs₀.1, hs₀.2]⟩, ?_, ?_⟩
            · rw [Route.eval, Route.eval, hsm, h0, h1, ← segPt_eq_lineMap, ← segPt_eq_lineMap]
              simp only [p, segPt_eq, Complex.real_smul]; push_cast; ring
            · rw [segVec_eq, h0, h1, hsm]
              have hv : p - r.point i.castSucc = s₀ • segVec r i := by
                simp only [p, segPt_eq, segVec_eq]; ring
              rw [hv, cross2_smul_left, cross2_self, mul_zero]
          · by_cases ha3 : a.val = i.val + 1
            · have hsm : segMap a = j := by
                simp [segMap, ha3]
              have h0 : r'.point a.castSucc = p := by
                simp only [r']
                simp [ha3]
              have h1 : r'.point a.succ = r.point j.succ := by
                simp only [r']
                have hn1 : ¬ (a.val + 1 ≤ i.val) := by omega
                have hn2 : ¬ (a.val + 1 = i.val + 1) := by omega
                simp only [Fin.val_succ, hn1, hn2, ↓reduceDIte]
                congr 1; ext; dsimp [d]; omega
              refine ⟨t₀ + t * (1 - t₀),
                ⟨by nlinarith [ht.1, ht₀.1, ht₀.2], by nlinarith [ht.2, ht₀.1, ht₀.2]⟩, ?_, ?_⟩
              · rw [Route.eval, Route.eval, hsm, h0, h1, ← segPt_eq_lineMap, ← segPt_eq_lineMap]
                rw [show p = segPt (r.point j.castSucc) (r.point j.succ) t₀ from hpeq]
                simp only [segPt_eq, Complex.real_smul]; push_cast; ring
              · rw [segVec_eq, h0, h1, hsm]
                have hv : r.point j.succ - p = (1 - t₀) • segVec r j := by
                  rw [show p = segPt (r.point j.castSucc) (r.point j.succ) t₀ from hpeq]
                  simp only [segPt_eq, segVec_eq, Complex.real_smul]; push_cast; ring
                rw [hv, cross2_smul_left, cross2_self, mul_zero]
            · have hsm : segMap a = ⟨a.val + d, by
                  have := a.isLt; simp only [Route.segments, r'] at this
                  simp [Route.segments]; omega⟩ := by
                have hn1 : ¬ (a.val ≤ i.val) := by omega
                have hn2 : ¬ (a.val = i.val + 1) := by omega
                simp [segMap, hn1, hn2]
              have h0 : r'.point a.castSucc = r.point (segMap a).castSucc := by
                simp only [r', hsm]
                have hn1 : ¬ (a.val ≤ i.val) := by omega
                have hn2 : ¬ (a.val = i.val + 1) := by omega
                simp [hn1, hn2]
              have h1 : r'.point a.succ = r.point (segMap a).succ := by
                simp only [r', hsm]
                have hn1 : ¬ (a.val + 1 ≤ i.val) := by omega
                have hn2 : ¬ (a.val + 1 = i.val + 1) := by omega
                simp only [Fin.val_succ, hn1, hn2, ↓reduceDIte]
                congr 1; ext; simp; omega
              refine ⟨t, ht, by rw [Route.eval, Route.eval, h0, h1], ?_⟩
              rw [segVec_eq, segVec_eq, h0, h1, cross2_self]
      have hsegVec_ne : ∀ a : Fin r'.segments, segVec r' a ≠ 0 := by
        intro a hzero
        obtain ⟨s, hs, hev, _⟩ := hseg_sub a (1 / 2) ⟨by norm_num, by norm_num⟩
        have hmid : r'.eval a (1 / 2) = r'.point a.castSucc := by
          rw [Route.eval, ← segPt_eq_lineMap, segPt_eq, ← segVec_eq, hzero, smul_zero, add_zero]
        have hopen : OnOpenSeg (r.point (segMap a).castSucc) (r.point (segMap a).succ)
            (r'.point a.castSucc) := (onOpenSeg_iff _ _ _).mpr
          ⟨s, hs, (segPt_eq_lineMap _ _ _).trans (hev.symm.trans hmid)⟩
        by_cases h1 : a.val ≤ i.val
        · have : r'.point a.castSucc = r.point ⟨a.val, by omega⟩ := by simp [r', h1]
          rw [this] at hopen
          exact h_pt_not_open (segMap a) ⟨a.val, by omega⟩ hopen
        · by_cases h2 : a.val = i.val + 1
          · have h0 : r'.point a.castSucc = p := by simp [r', h2]
            have hp_on : r.point j.succ = p := by
              have h1' : r'.point a.succ = r.point j.succ := by
                simp only [r']
                have hn1 : ¬ (a.val + 1 ≤ i.val) := by omega
                have hn2 : ¬ (a.val + 1 = i.val + 1) := by omega
                simp only [Fin.val_succ, hn1, hn2, ↓reduceDIte]
                congr 1; ext; dsimp [d]; omega
              rw [segVec_eq, h0, h1'] at hzero
              exact sub_eq_zero.mp hzero
            exact right_not_onOpenSeg (hseg_ne j)
              ((onOpenSeg_iff _ _ _).mpr ⟨t₀, ht₀, hpeq.symm.trans hp_on.symm⟩)
          · have ha_lt : a.val < r.bends - d + 1 := by
              simpa [Route.segments, r'] using a.isLt
            have : r'.point a.castSucc = r.point ⟨a.val + d, by omega⟩ := by simp [r', h1, h2]
            rw [this] at hopen
            exact h_pt_not_open (segMap a) ⟨a.val + d, by omega⟩ hopen
      have hr'_inj : Function.Injective r'.point := by
        intro k₁ k₂ h
        have hk1_lt : k₁.val < r.bends - d + 2 := by simp [r']
        have hk2_lt : k₂.val < r.bends - d + 2 := by simp [r']
        dsimp only [r'] at h
        split_ifs at h with h1 h2 h3 h4 h5 h6
        · exact Fin.ext (by simpa [Fin.ext_iff] using h_pt_inj h)
        · exact absurd ((onOpenSeg_iff _ _ _).mpr ⟨s₀, hs₀, h.symm⟩)
            (h_pt_not_open i ⟨k₁.val, by omega⟩)
        · have := h_pt_inj h
          simp only [Fin.ext_iff] at this
          dsimp [d] at this; omega
        · exact absurd ((onOpenSeg_iff _ _ _).mpr ⟨s₀, hs₀, h⟩)
            (h_pt_not_open i ⟨k₂.val, by omega⟩)
        · exact Fin.ext (by omega)
        · exact absurd ((onOpenSeg_iff _ _ _).mpr ⟨s₀, hs₀, h⟩)
            (h_pt_not_open i ⟨k₂.val + d, by omega⟩)
        · have := h_pt_inj h
          simp only [Fin.ext_iff] at this
          dsimp [d] at this; omega
        · exact absurd ((onOpenSeg_iff _ _ _).mpr ⟨s₀, hs₀, h.symm⟩)
            (h_pt_not_open i ⟨k₁.val + d, by omega⟩)
        · have := h_pt_inj h
          simp only [Fin.ext_iff] at this
          exact Fin.ext (by omega)
      have hr'_not_open : ∀ (a : Fin r'.segments) (k : Fin (r'.bends + 2)),
          ¬ OnOpenSeg (r'.point a.castSucc) (r'.point a.succ) (r'.point k) := by
        intro a k ho
        obtain ⟨t, ht, heq⟩ := (onOpenSeg_iff _ _ _).mp ho
        obtain ⟨s, hs, hev, _⟩ := hseg_sub a t ht
        have hp_on : OnOpenSeg (r.point (segMap a).castSucc) (r.point (segMap a).succ)
            (r'.point k) := (onOpenSeg_iff _ _ _).mpr
          ⟨s, hs, (segPt_eq_lineMap _ _ _).trans
            (hev.symm.trans ((segPt_eq_lineMap _ _ _).symm.trans heq))⟩
        by_cases h1 : k.val ≤ i.val
        · have hk : r'.point k = r.point ⟨k.val, by omega⟩ := by simp [r', h1]
          rw [hk] at hp_on
          exact h_pt_not_open (segMap a) ⟨k.val, by omega⟩ hp_on
        · by_cases h2 : k.val = i.val + 1
          · have hk : r'.point k = p := by simp [r', h2]
            rw [hk] at heq hp_on
            by_cases ha1 : a.val = i.val
            · have hright : r'.point a.succ = p := by
                simp only [r']
                have he : a.val + 1 = i.val + 1 := by omega
                simp [he]
              rw [← hright] at heq
              have hne_a : r'.point a.castSucc ≠ r'.point a.succ :=
                (sub_ne_zero.mp (by rw [← segVec_eq]; exact hsegVec_ne a)).symm
              exact right_not_onOpenSeg hne_a ((onOpenSeg_iff _ _ _).mpr ⟨t, ht, heq⟩)
            · by_cases ha2 : a.val = i.val + 1
              · have hleft : r'.point a.castSucc = p := by
                  simp only [r']
                  simp [ha2]
                rw [← hleft] at heq
                have hne_a : r'.point a.castSucc ≠ r'.point a.succ :=
                  (sub_ne_zero.mp (by rw [← segVec_eq]; exact hsegVec_ne a)).symm
                exact left_not_onOpenSeg hne_a ((onOpenSeg_iff _ _ _).mpr ⟨t, ht, heq⟩)
              · have hne_i : segMap a ≠ i := by
                  intro he
                  dsimp only [segMap] at he
                  by_cases hle : a.val ≤ i.val
                  · simp only [hle, ↓reduceDIte] at he
                    exact ha1 (by simpa [Fin.ext_iff] using he)
                  · by_cases h' : a.val = i.val + 1
                    · exact ha2 h'
                    · simp only [hle, h', ↓reduceDIte] at he
                      have : a.val + d = i.val := by simpa [Fin.ext_iff] using he
                      omega
                have hne_j : segMap a ≠ j := by
                  intro he
                  dsimp only [segMap] at he
                  by_cases hle : a.val ≤ i.val
                  · simp only [hle, ↓reduceDIte] at he
                    have : a.val = j.val := by simpa [Fin.ext_iff] using he
                    omega
                  · by_cases h' : a.val = i.val + 1
                    · exact ha2 h'
                    · simp only [hle, h', ↓reduceDIte] at he
                      have : a.val + d = j.val := by simpa [Fin.ext_iff] using he
                      dsimp [d] at this; omega
                obtain ⟨s', hs', heqs'⟩ := (onOpenSeg_iff _ _ _).mp hp_on
                have horth_i : Orthogonal (segVec r (segMap a)) (segVec r i) :=
                  h_self_rac (segMap a) i hne_i
                    ((segProperCrosses_iff _ _ _ _).mpr ⟨s', hs', s₀, hs₀, heqs'⟩)
                have horth_j : Orthogonal (segVec r (segMap a)) (segVec r j) :=
                  h_self_rac (segMap a) j hne_j
                    ((segProperCrosses_iff _ _ _ _).mpr ⟨s', hs', t₀, ht₀, heqs'.trans hpeq⟩)
                have hpar : cross2 (segVec r i) (segVec r j) = 0 :=
                  cross2_eq_zero_of_orthogonal
                    (by rw [segVec_eq]; exact sub_ne_zero.mpr (hseg_ne (segMap a)).symm)
                    horth_i.symm horth_j.symm
                exact cross2_ne_zero_of_orthogonal
                  (by rw [segVec_eq]; exact sub_ne_zero.mpr (hseg_ne i).symm)
                  (by rw [segVec_eq]; exact sub_ne_zero.mpr (hseg_ne j).symm)
                  horth_ij hpar
          · have hk_lt : k.val < r.bends - d + 2 := by simp [r']
            have hk : r'.point k = r.point ⟨k.val + d, by omega⟩ := by simp [r', h1, h2]
            rw [hk] at hp_on
            exact h_pt_not_open (segMap a) ⟨k.val + d, by omega⟩ hp_on
      have hr'_rac : ∀ (a₁ a₂ : Fin r'.segments), a₁ ≠ a₂ →
          SegProperCrosses (r'.point a₁.castSucc) (r'.point a₁.succ)
            (r'.point a₂.castSucc) (r'.point a₂.succ) →
          Orthogonal (segVec r' a₁) (segVec r' a₂) := by
        intro a₁ a₂ hne hc
        obtain ⟨s₁, hs₁, s₂, hs₂, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hc
        obtain ⟨u₁, hu₁, hev₁, hcr₁⟩ := hseg_sub a₁ s₁ hs₁
        obtain ⟨u₂, hu₂, hev₂, hcr₂⟩ := hseg_sub a₂ s₂ hs₂
        have horth := h_self_rac (segMap a₁) (segMap a₂) (fun h => hne (hsegMap_inj h))
          ((segProperCrosses_iff _ _ _ _).mpr ⟨u₁, hu₁, u₂, hu₂, by
            rw [segPt_eq_lineMap, segPt_eq_lineMap]
            exact hev₁.symm.trans ((segPt_eq_lineMap _ _ _).symm.trans
              (heq.trans ((segPt_eq_lineMap _ _ _).trans hev₂)))⟩)
        have hv1 : segVec r (segMap a₁) ≠ 0 := by
          rw [segVec_eq]; exact sub_ne_zero.mpr (hseg_ne (segMap a₁)).symm
        have hv2 : segVec r (segMap a₂) ≠ 0 := by
          rw [segVec_eq]; exact sub_ne_zero.mpr (hseg_ne (segMap a₂)).symm
        have h1 := horth.of_cross2_left hv1 (by rw [cross2_antisymm, hcr₁, neg_zero])
        exact (h1.symm.of_cross2_left hv2 (by rw [cross2_antisymm, hcr₂, neg_zero])).symm
      obtain ⟨q, hqb, hqs, hqf, hqsim, hqbends, hqopen⟩ :=
        ih r' hr'_bends hr'_inj hr'_not_open hr'_rac
      refine ⟨q, hqb.trans (by simp [r']), hqs.trans hr'_start, hqf.trans hr'_finish,
        hqsim, ?_, ?_⟩
      · intro l
        rcases hqbends l with ⟨k', hk'⟩ | ⟨a₁, a₂, hne, ho₁, ho₂, _⟩
        · by_cases h1 : k'.val + 1 ≤ i.val
          · left
            refine ⟨⟨k'.val, by omega⟩, ?_⟩
            rw [hk']; simp only [r', Fin.val_castSucc, Fin.val_succ, h1, ↓reduceDIte]; rfl
          · by_cases h2 : k'.val + 1 = i.val + 1
            · right
              have hle : ¬ (i.val + 1 ≤ i.val) := by omega
              refine ⟨i, j, hne_ij, ?_, ?_, horth_ij⟩
              · rw [hk']
                simp only [r', Fin.val_castSucc, Fin.val_succ, h2, hle, ↓reduceDIte]
                exact (onOpenSeg_iff _ _ _).mpr ⟨s₀, hs₀, rfl⟩
              · rw [hk']
                simp only [r', Fin.val_castSucc, Fin.val_succ, h2, hle, ↓reduceDIte]
                exact (onOpenSeg_iff _ _ _).mpr ⟨t₀, ht₀, hpeq.symm⟩
            · left
              refine ⟨⟨k'.val + d, by have := k'.isLt; simp only [r'] at this; omega⟩, ?_⟩
              rw [hk']
              simp only [r', Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
              congr 1; ext; simp; omega
        · right
          obtain ⟨s₁, hs₁, he₁⟩ := (onOpenSeg_iff _ _ _).mp ho₁
          obtain ⟨s₂, hs₂, he₂⟩ := (onOpenSeg_iff _ _ _).mp ho₂
          obtain ⟨u₁, hu₁, hev₁, _⟩ := hseg_sub a₁ s₁ hs₁
          obtain ⟨u₂, hu₂, hev₂, _⟩ := hseg_sub a₂ s₂ hs₂
          have hpt1 : segPt (r.point (segMap a₁).castSucc) (r.point (segMap a₁).succ) u₁ =
              q.point l.succ.castSucc :=
            (segPt_eq_lineMap _ _ _).trans
              (hev₁.symm.trans ((segPt_eq_lineMap _ _ _).symm.trans he₁))
          have hpt2 : segPt (r.point (segMap a₂).castSucc) (r.point (segMap a₂).succ) u₂ =
              q.point l.succ.castSucc :=
            (segPt_eq_lineMap _ _ _).trans
              (hev₂.symm.trans ((segPt_eq_lineMap _ _ _).symm.trans he₂))
          refine ⟨segMap a₁, segMap a₂, fun h => hne (hsegMap_inj h),
            (onOpenSeg_iff _ _ _).mpr ⟨u₁, hu₁, hpt1⟩,
            (onOpenSeg_iff _ _ _).mpr ⟨u₂, hu₂, hpt2⟩, ?_⟩
          exact h_self_rac (segMap a₁) (segMap a₂) (fun h => hne (hsegMap_inj h))
            ((segProperCrosses_iff _ _ _ _).mpr ⟨u₁, hu₁, u₂, hu₂, hpt1.trans hpt2.symm⟩)
      · intro a t ht
        obtain ⟨a', t', ht', hev', hcr'⟩ := hqopen a t ht
        obtain ⟨u, hu, hevu, hcru⟩ := hseg_sub a' t' ht'
        exact ⟨segMap a', u, hu, hev'.trans hevu,
          cross2_eq_zero_trans (hsegVec_ne a') hcr' hcru⟩
    · push Not at hcross
      have hno_cross : ∀ (i j : Fin r.segments), i ≠ j →
          ¬ SegProperCrosses (r.point i.castSucc) (r.point i.succ)
            (r.point j.castSucc) (r.point j.succ) := by
        intro i j hne hc
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hcross i j hlt hc
        · obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hc
          exact hcross j i hgt ((segProperCrosses_iff _ _ _ _).mpr ⟨t, ht, s, hs, heq.symm⟩)
      have hsim : r.IsSimple := by
        intro i₁ i₂ t₁ t₂ ht₁ ht₂ heq
        by_cases hi : i₁ = i₂
        · subst hi
          left
          have ht : t₁ = t₂ := AffineMap.lineMap_injective ℝ (hseg_ne i₁) heq
          rw [ht]
        · have ht1_end : t₁ = 0 ∨ t₁ = 1 := by
            by_contra h1
            push Not at h1
            have ht1_oo : t₁ ∈ Set.Ioo (0 : ℝ) 1 :=
              ⟨lt_of_le_of_ne ht₁.1 (Ne.symm h1.1), lt_of_le_of_ne ht₁.2 h1.2⟩
            by_cases h20 : t₂ = 0
            · subst h20
              have heq' : segPt (r.point i₁.castSucc) (r.point i₁.succ) t₁ = r.point i₂.castSucc :=
                (segPt_eq_lineMap _ _ _).trans (by simpa [Route.eval] using heq)
              exact h_pt_not_open i₁ i₂.castSucc ((onOpenSeg_iff _ _ _).mpr ⟨t₁, ht1_oo, heq'⟩)
            · by_cases h21 : t₂ = 1
              · subst h21
                have heq' : segPt (r.point i₁.castSucc) (r.point i₁.succ) t₁ = r.point i₂.succ :=
                  (segPt_eq_lineMap _ _ _).trans (by simpa [Route.eval] using heq)
                exact h_pt_not_open i₁ i₂.succ ((onOpenSeg_iff _ _ _).mpr ⟨t₁, ht1_oo, heq'⟩)
              · have ht2_oo : t₂ ∈ Set.Ioo (0 : ℝ) 1 :=
                  ⟨lt_of_le_of_ne ht₂.1 (Ne.symm h20), lt_of_le_of_ne ht₂.2 h21⟩
                exact hno_cross i₁ i₂ hi ((segProperCrosses_iff _ _ _ _).mpr
                  ⟨t₁, ht1_oo, t₂, ht2_oo, (segPt_eq_lineMap _ _ _).trans
                    (heq.trans (segPt_eq_lineMap _ _ _).symm)⟩)
          have ht2_end : t₂ = 0 ∨ t₂ = 1 := by
            by_contra h2
            push Not at h2
            have ht2_oo : t₂ ∈ Set.Ioo (0 : ℝ) 1 :=
              ⟨lt_of_le_of_ne ht₂.1 (Ne.symm h2.1), lt_of_le_of_ne ht₂.2 h2.2⟩
            rcases ht1_end with rfl | rfl
            · have heq' : segPt (r.point i₂.castSucc) (r.point i₂.succ) t₂ = r.point i₁.castSucc :=
                (segPt_eq_lineMap _ _ _).trans (by simpa [Route.eval] using heq.symm)
              exact h_pt_not_open i₂ i₁.castSucc ((onOpenSeg_iff _ _ _).mpr ⟨t₂, ht2_oo, heq'⟩)
            · have heq' : segPt (r.point i₂.castSucc) (r.point i₂.succ) t₂ = r.point i₁.succ :=
                (segPt_eq_lineMap _ _ _).trans (by simpa [Route.eval] using heq.symm)
              exact h_pt_not_open i₂ i₁.succ ((onOpenSeg_iff _ _ _).mpr ⟨t₂, ht2_oo, heq'⟩)
          rcases ht1_end with rfl | rfl <;> rcases ht2_end with rfl | rfl
          · have hpt : r.point i₁.castSucc = r.point i₂.castSucc := by simpa [Route.eval] using heq
            exact absurd (Fin.ext (by simpa [Fin.ext_iff] using h_pt_inj hpt)) hi
          · have hpt : r.point i₁.castSucc = r.point i₂.succ := by simpa [Route.eval] using heq
            have hval : i₁.val = i₂.val + 1 := by simpa [Fin.ext_iff] using h_pt_inj hpt
            left; simp only [Route.position, add_zero]; exact_mod_cast hval
          · have hpt : r.point i₁.succ = r.point i₂.castSucc := by simpa [Route.eval] using heq
            have hval : i₁.val + 1 = i₂.val := by simpa [Fin.ext_iff] using h_pt_inj hpt
            left; simp only [Route.position, add_zero]; exact_mod_cast hval
          · have hpt : r.point i₁.succ = r.point i₂.succ := by simpa [Route.eval] using heq
            have hval : i₁.val + 1 = i₂.val + 1 := by simpa [Fin.ext_iff] using h_pt_inj hpt
            exact absurd (Fin.ext (by omega)) hi
      exact ⟨r, le_rfl, rfl, rfl, hsim, fun m => Or.inl ⟨m, rfl⟩,
        fun j t ht => ⟨j, t, ht, rfl, cross2_self _⟩⟩

end Papers.arxiv_2308_10600
