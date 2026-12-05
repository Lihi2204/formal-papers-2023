module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.NonlinearityCyclesGeometry

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_00147.NonlinearityPaths
import Papers.arxiv_2303_00147.PolygonGeometry
import TauCeti.Topology.FilledHull

/-!
# Nonlinearity Separation for Surrounding Polygons and Polygonalizations (Section 5)

Formalizes the surrounding-polygon enumeration lower bound and Theorem 5.2 of David Eppstein's
*"Non-crossing Hamiltonian Paths and Cycles in Output-Polynomial Time"* (`arXiv:2303.00147`,
Section 5, lines 621–635):

* `sum_choose_le_numSurroundingPolygons_pseudotriangleSet`: lower bound matching Eppstein's
  exact formula `∑_{a+b+c=n-3} (a + 1) * choose (a + b) a * choose (b + c) b ≤ #surround`.
* `fib_le_numSurroundingPolygons_pseudotriangleSet`: Chu–Vandermonde and diagonal Fibonacci
  reduction `Nat.fib (2 * (n - 3) + 2) ≤ #surround(pseudotriangleSet n)`.
* `exists_surrounding_ge_poly_pow_log2_phi_add_one` (**Theorem 5.2**): for every `ε > 0` and
  `N : ℕ`, there exists `S` of size `≥ N` with
  `#surround(S) ≥ (#poly(S)) ^ (log_2 (φ + 1) - ε)` and both counts exponential in `|S|`, where
  `φ = (1 + √5) / 2`.

## Main results

* `sum_choose_le_numSurroundingPolygons_pseudotriangleSet`
* `fib_le_numSurroundingPolygons_pseudotriangleSet`
* `exists_surrounding_ge_poly_pow_log2_phi_add_one`
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Interleaved Inner/Outer Path Construction and Surrounding-Polygon Lower Bound -/

/-- Builds a directed path starting at `cur` by popping from `outer` on `true` and from `inner` on
`false`. -/
private def buildAltPath (outer inner : List ℕ) : List Bool → List ℕ
  | [] => []
  | true :: bs =>
      match outer with
      | [] => []
      | o :: os => o :: buildAltPath os inner bs
  | false :: bs =>
      match inner with
      | [] => []
      | i :: is => i :: buildAltPath outer is bs

/-- Cyclic-interval invariant for alternating paths on a parabola subset:
`outer` lists the outer vertices in cyclic-predecessor order (`< i_min` decreasing, then `> i_max`
decreasing), `inner` lists `I_in` in strictly increasing order (`i_min < in_0 < ... < i_max`), and
every prefix popped from `outer`/`inner` yields a valid `isParabolaHamPath`. -/
private theorem isParabolaHamPath_of_alt_step
    (i_min i_max : ℕ) (hi_lt : i_min < i_max) :
    ∀ (bs : List Bool) (cur : ℕ) (outer inner : List ℕ),
      bs.count true = outer.length →
      bs.count false = inner.length →
      inner.Pairwise (· < ·) →
      (∀ x ∈ inner, i_min < x ∧ x < i_max) →
      (∃ oL oR : List ℕ, outer = oL ++ oR ∧
        oL.Pairwise (· > ·) ∧ (∀ x ∈ oL, x < i_min) ∧
        oR.Pairwise (· > ·) ∧ (∀ x ∈ oR, i_max < x)) →
      ((i_min ≤ cur ∧ cur < i_max ∧ ∀ x ∈ inner, cur < x) ∨
       (cur < i_min ∧ ∀ x ∈ outer, x < cur ∨ i_max < x) ∨
       (i_max < cur ∧ ∀ x ∈ outer, i_max < x ∧ x < cur)) →
      isParabolaHamPath (cur :: buildAltPath outer inner bs ++ [i_max]).toFinset
        (cur :: buildAltPath outer inner bs ++ [i_max]) := by
  intro bs
  induction bs with
  | nil =>
      intro cur outer inner hct hcf _ _ _ hcur
      have ho : outer = [] := List.length_eq_zero_iff.mp (by simpa using hct.symm)
      have hi : inner = [] := List.length_eq_zero_iff.mp (by simpa using hcf.symm)
      subst ho; subst hi
      have hne : cur ≠ i_max := by rcases hcur with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      refine isParabolaHamPath_iff.mpr ⟨by simp [buildAltPath, hne], rfl, fun i j hi hj hij ↦ ?_⟩
      simp [buildAltPath] at hi hj; omega
  | cons b bs' ih =>
      intro cur outer inner hct hcf hIn_pw hIn_rng hOut hcur
      obtain ⟨oL, oR, hOut_eq, hoL_pw, hoL_rng, hoR_pw, hoR_rng⟩ := hOut
      have hlen_build : ∀ (o i : List ℕ) (bs₀ : List Bool),
          bs₀.count true = o.length → bs₀.count false = i.length →
          (buildAltPath o i bs₀).toFinset = o.toFinset ∪ i.toFinset ∧
          (buildAltPath o i bs₀).length = o.length + i.length := by
        intro o i bs₀; induction bs₀ generalizing o i with
        | nil =>
            intro h1 h2
            have ho0 : o = [] := List.length_eq_zero_iff.mp (by simpa using h1.symm)
            have hi0 : i = [] := List.length_eq_zero_iff.mp (by simpa using h2.symm)
            subst ho0; subst hi0; simp [buildAltPath]
        | cons b₀ bs₁ ihb =>
            intro h1 h2
            cases b₀ with
            | true =>
                cases o with
                | nil => simp at h1
                | cons o₀ os =>
                    simp only [List.count_cons, beq_self_eq_true, beq_iff_eq,
                      Bool.true_eq_false, ↓reduceIte, add_zero, List.length_cons] at h1 h2
                    obtain ⟨htf, hlen⟩ := ihb os i (by omega) (by omega)
                    simp only [buildAltPath, List.toFinset_cons, htf, List.length_cons, hlen]
                    exact ⟨by ext z; simp, by omega⟩
            | false =>
                cases i with
                | nil => simp at h2
                | cons i₀ is =>
                    simp only [List.count_cons, beq_self_eq_true, beq_iff_eq,
                      Bool.false_eq_true, ↓reduceIte, add_zero, List.length_cons] at h1 h2
                    obtain ⟨htf, hlen⟩ := ihb o is (by omega) (by omega)
                    simp only [buildAltPath, List.toFinset_cons, htf, List.length_cons, hlen]
                    exact ⟨by ext z; simp, by omega⟩
      cases b with
      | true =>
          cases outer with
          | nil => simp at hct
          | cons o os =>
              simp only [List.count_cons, beq_self_eq_true, beq_iff_eq,
                Bool.true_eq_false, ↓reduceIte, add_zero, List.length_cons] at hct hcf
              have htail_out : (∃ oL' oR' : List ℕ, os = oL' ++ oR' ∧
                  oL'.Pairwise (· > ·) ∧ (∀ x ∈ oL', x < i_min) ∧
                  oR'.Pairwise (· > ·) ∧ (∀ x ∈ oR', i_max < x)) ∧
                  ((o < i_min ∧ ∀ x ∈ os, x < o ∨ i_max < x) ∨
                   (i_max < o ∧ ∀ x ∈ os, i_max < x ∧ x < o)) := by
                cases oL with
                | nil =>
                    cases oR with
                    | nil => simp at hOut_eq
                    | cons r rs =>
                        simp only [List.nil_append, List.cons.injEq] at hOut_eq
                        rcases hOut_eq with ⟨rfl, rfl⟩
                        obtain ⟨hr_gt, hrs_pw⟩ := List.pairwise_cons.mp hoR_pw
                        exact ⟨⟨[], os, rfl, List.Pairwise.nil, fun _ h ↦ by simp at h,
                          hrs_pw, fun x hx ↦ hoR_rng x (List.mem_cons_of_mem _ hx)⟩,
                          Or.inr ⟨hoR_rng o (by simp), fun x hx ↦
                            ⟨hoR_rng x (List.mem_cons_of_mem _ hx), hr_gt x hx⟩⟩⟩
                | cons l ls =>
                    simp only [List.cons_append, List.cons.injEq] at hOut_eq
                    rcases hOut_eq with ⟨rfl, rfl⟩
                    obtain ⟨hl_gt, hls_pw⟩ := List.pairwise_cons.mp hoL_pw
                    refine ⟨⟨ls, oR, rfl, hls_pw, fun x hx ↦ hoL_rng x (by simp [hx]),
                      hoR_pw, hoR_rng⟩, Or.inl ⟨hoL_rng o (by simp), fun x hx ↦ ?_⟩⟩
                    rcases List.mem_append.mp hx with h1 | h2
                    · exact Or.inl (hl_gt x h1)
                    · exact Or.inr (hoR_rng x h2)
              have htail_ham := ih o os inner (by omega) (by omega) hIn_pw hIn_rng
                htail_out.1 (Or.inr htail_out.2)
              let tail := o :: buildAltPath os inner bs' ++ [i_max]
              have hcur_not_tail : cur ∉ tail := by
                intro hm
                have htf_tail : tail.toFinset =
                    insert o (os.toFinset ∪ inner.toFinset ∪ {i_max}) := by
                  have := (hlen_build os inner bs' (by omega) (by omega)).1
                  ext z; simp only [tail, List.cons_append, List.mem_toFinset, List.mem_cons,
                    List.mem_append, List.not_mem_nil, or_false, Finset.mem_insert,
                    Finset.mem_union, Finset.mem_singleton]
                  rw [← List.mem_toFinset, this, Finset.mem_union, List.mem_toFinset,
                    List.mem_toFinset]
                have hmem' := htf_tail ▸ List.mem_toFinset.mpr hm
                simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset,
                  Finset.mem_singleton] at hmem'
                have ho_mem : o ∈ o :: os := by simp
                rcases hcur with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rcases hmem' with rfl | ((h | h) | rfl)
                  · rcases htail_out.2 with ⟨ho_lt, _⟩ | ⟨ho_gt, _⟩ <;> omega
                  · obtain ⟨oL', oR', hEq, _, hoL', _, hoR'⟩ := htail_out.1
                    rw [hEq, List.mem_append] at h
                    rcases h with h' | h'
                    · have := hoL' cur h'; omega
                    · have := hoR' cur h'; omega
                  · have := h3 cur h; omega
                  · omega
                · rcases hmem' with rfl | ((h | h) | rfl)
                  · have := h2 cur ho_mem; omega
                  · have := h2 cur (List.mem_cons_of_mem o h); omega
                  · have := hIn_rng cur h; omega
                  · omega
                · rcases hmem' with rfl | ((h | h) | rfl)
                  · have := h2 cur ho_mem; omega
                  · have := h2 cur (List.mem_cons_of_mem o h); omega
                  · have := hIn_rng cur h; omega
                  · omega
              let S_all := (cur :: tail).toFinset
              have hS_er : S_all.erase cur = tail.toFinset := by
                ext z; simp only [S_all, List.toFinset_cons, Finset.mem_erase, Finset.mem_insert]
                constructor
                · rintro ⟨hne, rfl | hz⟩
                  · exact absurd rfl hne
                  · exact hz
                · intro hz; exact ⟨fun h ↦ hcur_not_tail (h ▸ List.mem_toFinset.mp hz), Or.inr hz⟩
              have hS2 : 2 ≤ S_all.card := by
                have hcur_ne_o : cur ≠ o := fun h ↦ hcur_not_tail (h ▸ by simp [tail])
                exact Finset.one_lt_card.mpr
                  ⟨cur, by simp [S_all], o, by simp [S_all, tail], hcur_ne_o⟩
              have hstep : o = nextCyclic S_all cur ∨ o = prevCyclic S_all cur := by
                have hcur_ne_o : cur ≠ o := fun h ↦ hcur_not_tail (h ▸ by simp [tail])
                rw [eq_nextCyclic_or_prevCyclic_iff hS2 (by simp [S_all]) (by simp [S_all, tail])
                  hcur_ne_o]
                have hmem_S : ∀ z ∈ S_all,
                    z = cur ∨ z = o ∨ z ∈ os ∨ z ∈ inner ∨ z = i_max := fun z hz ↦ by
                  have htf_b := (hlen_build os inner bs' (by omega) (by omega)).1
                  simp only [S_all, tail, List.cons_append, List.mem_toFinset, List.mem_cons,
                    List.mem_append, List.not_mem_nil, or_false] at hz
                  rcases hz with rfl | rfl | hz'
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · rcases hz' with hb | rfl
                    · rcases Finset.mem_union.mp (htf_b ▸ List.mem_toFinset.mpr hb) with h1 | h2
                      · exact Or.inr (Or.inr (Or.inl (List.mem_toFinset.mp h1)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_toFinset.mp h2))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
                rcases hcur with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rcases htail_out.2 with ⟨ho_lt, hos_rng⟩ | ⟨ho_gt, hos_rng⟩
                  · left; intro z hz ⟨hlo, hhi⟩
                    rcases hmem_S z hz with rfl | rfl | h | h | rfl
                    · omega
                    · omega
                    · have := hos_rng z h; omega
                    · have := h3 z h; omega
                    · omega
                  · right; intro z hz
                    rcases hmem_S z hz with rfl | rfl | h | h | rfl
                    · omega
                    · omega
                    · have := hos_rng z h; omega
                    · have := h3 z h; have := hIn_rng z h; omega
                    · omega
                · rcases htail_out.2 with ⟨ho_lt, hos_rng⟩ | ⟨ho_gt, hos_rng⟩
                  · have ho_lt_cur : o < cur := by have := h2 o (by simp); omega
                    left; intro z hz ⟨hlo, hhi⟩
                    rcases hmem_S z hz with rfl | rfl | h | h | rfl
                    · omega
                    · omega
                    · have := hos_rng z h; omega
                    · have := hIn_rng z h; omega
                    · omega
                  · right; intro z hz
                    rcases hmem_S z hz with rfl | rfl | h | h | rfl
                    · omega
                    · omega
                    · have := hos_rng z h; omega
                    · have := hIn_rng z h; omega
                    · omega
                · rcases htail_out.2 with ⟨ho_lt, _⟩ | ⟨ho_gt, hos_rng⟩
                  · have := h2 o (by simp); omega
                  · have ho_lt_cur : o < cur := (h2 o (by simp)).2
                    left; intro z hz ⟨hlo, hhi⟩
                    rcases hmem_S z hz with rfl | rfl | h | h | rfl
                    · omega
                    · omega
                    · have := hos_rng z h; omega
                    · have := hIn_rng z h; omega
                    · omega
              change isParabolaHamPath S_all (cur :: o :: (buildAltPath os inner bs' ++ [i_max]))
              exact (isParabolaHamPath_cons_cons_iff hS2 (by simp [S_all])).mpr
                ⟨hstep, hS_er.symm ▸ htail_ham⟩
      | false =>
          cases inner with
          | nil => simp at hcf
          | cons iv is =>
              simp only [List.count_cons, beq_self_eq_true, beq_iff_eq,
                Bool.false_eq_true, ↓reduceIte, add_zero, List.length_cons] at hct hcf
              obtain ⟨hiv_lt, his_pw⟩ := List.pairwise_cons.mp hIn_pw
              have hiv_rng := hIn_rng iv (by simp)
              have htail_ham := ih iv outer is (by omega) (by omega) his_pw
                (fun x hx ↦ hIn_rng x (by simp [hx]))
                ⟨oL, oR, hOut_eq, hoL_pw, hoL_rng, hoR_pw, hoR_rng⟩
                (Or.inl ⟨by omega, hiv_rng.2, hiv_lt⟩)
              let tail := iv :: buildAltPath outer is bs' ++ [i_max]
              have hcur_not_tail : cur ∉ tail := by
                intro hm
                have htf_tail : tail.toFinset =
                    insert iv (outer.toFinset ∪ is.toFinset ∪ {i_max}) := by
                  have := (hlen_build outer is bs' (by omega) (by omega)).1
                  ext z; simp only [tail, List.cons_append, List.mem_toFinset, List.mem_cons,
                    List.mem_append, List.not_mem_nil, or_false, Finset.mem_insert,
                    Finset.mem_union, Finset.mem_singleton]
                  rw [← List.mem_toFinset, this, Finset.mem_union, List.mem_toFinset,
                    List.mem_toFinset]
                have hmem' := htf_tail ▸ List.mem_toFinset.mpr hm
                simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset,
                  Finset.mem_singleton] at hmem'
                have hOut_rng_all : ∀ x ∈ outer, x < i_min ∨ i_max < x := fun x hx ↦ by
                  rw [hOut_eq, List.mem_append] at hx
                  rcases hx with h1 | h2
                  · exact Or.inl (hoL_rng x h1)
                  · exact Or.inr (hoR_rng x h2)
                rcases hcur with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rcases hmem' with rfl | ((h | h) | rfl)
                  · have := h3 cur (by simp); omega
                  · have := hOut_rng_all cur h; omega
                  · have := h3 cur (by simp [h]); omega
                  · omega
                · rcases hmem' with rfl | ((h | h) | rfl)
                  · omega
                  · have := h2 cur h; omega
                  · have := hIn_rng cur (by simp [h]); omega
                  · omega
                · rcases hmem' with rfl | ((h | h) | rfl)
                  · omega
                  · have := h2 cur h; omega
                  · have := hIn_rng cur (by simp [h]); omega
                  · omega
              let S_all := (cur :: tail).toFinset
              have hS_er : S_all.erase cur = tail.toFinset := by
                ext z; simp only [S_all, List.toFinset_cons, Finset.mem_erase, Finset.mem_insert]
                constructor
                · rintro ⟨hne, rfl | hz⟩
                  · exact absurd rfl hne
                  · exact hz
                · intro hz; exact ⟨fun h ↦ hcur_not_tail (h ▸ List.mem_toFinset.mp hz), Or.inr hz⟩
              have hS2 : 2 ≤ S_all.card := by
                have hcur_ne_iv : cur ≠ iv := fun h ↦ hcur_not_tail (h ▸ by simp [tail])
                exact Finset.one_lt_card.mpr
                  ⟨cur, by simp [S_all], iv, by simp [S_all, tail], hcur_ne_iv⟩
              have hstep : iv = nextCyclic S_all cur ∨ iv = prevCyclic S_all cur := by
                have hcur_ne_iv : cur ≠ iv := fun h ↦ hcur_not_tail (h ▸ by simp [tail])
                rw [eq_nextCyclic_or_prevCyclic_iff hS2 (by simp [S_all]) (by simp [S_all, tail])
                  hcur_ne_iv]
                have hmem_S : ∀ z ∈ S_all,
                    z = cur ∨ z = iv ∨ z ∈ outer ∨ z ∈ is ∨ z = i_max := fun z hz ↦ by
                  have htf_b := (hlen_build outer is bs' (by omega) (by omega)).1
                  simp only [S_all, tail, List.cons_append, List.mem_toFinset, List.mem_cons,
                    List.mem_append, List.not_mem_nil, or_false] at hz
                  rcases hz with rfl | rfl | hz'
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · rcases hz' with hb | rfl
                    · rcases Finset.mem_union.mp (htf_b ▸ List.mem_toFinset.mpr hb) with h1 | h2
                      · exact Or.inr (Or.inr (Or.inl (List.mem_toFinset.mp h1)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_toFinset.mp h2))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
                have hOut_rng_all : ∀ x ∈ outer, x < i_min ∨ i_max < x := fun x hx ↦ by
                  rw [hOut_eq, List.mem_append] at hx
                  rcases hx with h1 | h2
                  · exact Or.inl (hoL_rng x h1)
                  · exact Or.inr (hoR_rng x h2)
                rcases hcur with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have hci : cur < iv := h3 iv (by simp)
                  left; intro z hz ⟨hlo, hhi⟩
                  rcases hmem_S z hz with rfl | rfl | h | h | rfl
                  · omega
                  · omega
                  · have := hOut_rng_all z h; omega
                  · have := hiv_lt z h; omega
                  · omega
                · left; intro z hz ⟨hlo, hhi⟩
                  rcases hmem_S z hz with rfl | rfl | h | h | rfl
                  · omega
                  · omega
                  · have := h2 z h; omega
                  · have := hiv_lt z h; omega
                  · omega
                · right; intro z hz
                  rcases hmem_S z hz with rfl | rfl | h | h | rfl
                  · omega
                  · omega
                  · have := h2 z h; omega
                  · have := hiv_lt z h; have := hIn_rng z (by simp [h]); omega
                  · omega
              change isParabolaHamPath S_all (cur :: iv :: (buildAltPath outer is bs' ++ [i_max]))
              exact (isParabolaHamPath_cons_cons_iff hS2 (by simp [S_all])).mpr
                ⟨hstep, hS_er.symm ▸ htail_ham⟩

/-- Surrounding-polygon lower bound matching Eppstein's Section 5 formula (L623): for `4 ≤ n` with
`m = n - 3`,
$$\sum_{a=0}^m \sum_{b=0}^{m - a} (a + 1)\binom{a + b}{a}\binom{m - a}{b}
  \le \#\mathrm{surround}(\mathrm{pseudotriangleSet}(n)).$$ -/
theorem sum_choose_le_numSurroundingPolygons_pseudotriangleSet {n : ℕ} (hn : 4 ≤ n) :
    let m := n - 3
    ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m - a + 1),
      (a + 1) * Nat.choose (a + b) a * Nat.choose (m - a) b ≤
      numSurroundingPolygons (pseudotriangleSet n) := by
  classical
  intro m
  let outerList (l a : ℕ) : List ℕ :=
    (List.range l).reverse ++ ((List.range (a - l)).map (fun t ↦ m + 1 - t))
  let ParamSet : Finset ((ℕ × ℕ) × (ℕ × (Finset ℕ × List Bool))) :=
    (Finset.range (m + 1)).biUnion fun a ↦
      (Finset.range (m - a + 1)).biUnion fun b ↦
        (Finset.range (a + 1)).biUnion fun l ↦
          let i₁ := l
          let i₂ := l + (m - a) + 1
          (Finset.powersetCard b (Finset.Ioo i₁ i₂)).biUnion fun I_in ↦
            ((Finset.powersetCard a (Finset.range (a + b))).image fun A ↦
              (List.range (a + b)).map (fun j ↦ decide (j ∈ A))).image fun σ ↦
                ((a, b), (l, (I_in, σ)))
  have hParam_card : ParamSet.card =
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m - a + 1),
        (a + 1) * Nat.choose (a + b) a * Nat.choose (m - a) b := by
    have hcard_sig : ∀ a b : ℕ,
        (((Finset.powersetCard a (Finset.range (a + b))).image fun A ↦
          (List.range (a + b)).map (fun j ↦ decide (j ∈ A)))).card = Nat.choose (a + b) a := by
      intro a b
      rw [Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_range]
      intro A₁ hA₁ A₂ hA₂ heq
      have hsub1 := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hA₁)).1
      have hsub2 := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hA₂)).1
      ext j
      by_cases hj : j < a + b
      · have := congrArg (fun l ↦ l[j]?) heq
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
          List.getElem_map, List.getElem_map, List.getElem_range,
          Option.some.injEq] at this
        simpa using congrArg (· = true) this
      · exact ⟨fun h ↦ False.elim (hj (Finset.mem_range.mp (hsub1 h))),
          fun h ↦ False.elim (hj (Finset.mem_range.mp (hsub2 h)))⟩
    dsimp only [ParamSet]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [Finset.card_biUnion]
        · have hIoo : ∀ l ∈ Finset.range (a + 1),
              (Finset.Ioo l (l + (m - a) + 1)).card = m - a := fun l _ ↦ by
            rw [Nat.card_Ioo]; omega
          calc ∑ l ∈ Finset.range (a + 1),
                  ((Finset.powersetCard b (Finset.Ioo l (l + (m - a) + 1))).biUnion fun I_in ↦
                    ((Finset.powersetCard a (Finset.range (a + b))).image fun A ↦
                      (List.range (a + b)).map (fun j ↦ decide (j ∈ A))).image fun σ ↦
                        ((a, b), (l, (I_in, σ)))).card
              = ∑ l ∈ Finset.range (a + 1), Nat.choose (m - a) b * Nat.choose (a + b) a := by
                  refine Finset.sum_congr rfl fun l hl ↦ ?_
                  rw [Finset.card_biUnion]
                  · calc ∑ I_in ∈ Finset.powersetCard b (Finset.Ioo l (l + (m - a) + 1)),
                            (((Finset.powersetCard a (Finset.range (a + b))).image fun A ↦
                              (List.range (a + b)).map (fun j ↦ decide (j ∈ A))).image fun σ ↦
                                ((a, b), (l, (I_in, σ)))).card
                        = ∑ _I_in ∈ Finset.powersetCard b (Finset.Ioo l (l + (m - a) + 1)),
                            Nat.choose (a + b) a := by
                            refine Finset.sum_congr rfl fun I_in _ ↦ ?_
                            rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
                              hcard_sig a b]
                      _ = Nat.choose (m - a) b * Nat.choose (a + b) a := by
                            rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hIoo l hl]
                  · intro I₁ _ I₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
                    intro x hx1 hx2
                    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
                    obtain ⟨_, _, he⟩ := Finset.mem_image.mp hx2
                    simp only [Prod.mk.injEq, true_and] at he
                    exact hne he.1.symm
            _ = (a + 1) * Nat.choose (a + b) a * Nat.choose (m - a) b := by
                  rw [Finset.sum_const, smul_eq_mul, Finset.card_range]; ring
        · intro l₁ _ l₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨_, _, hx1'⟩ := Finset.mem_biUnion.mp hx1
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1'
          obtain ⟨_, _, hx2'⟩ := Finset.mem_biUnion.mp hx2
          obtain ⟨_, _, he⟩ := Finset.mem_image.mp hx2'
          simp only [Prod.mk.injEq, true_and] at he
          exact hne he.1.symm
      · intro b₁ _ b₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, h1a⟩ := Finset.mem_biUnion.mp hx1
        obtain ⟨_, _, h1b⟩ := Finset.mem_biUnion.mp h1a
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1b
        obtain ⟨_, _, h2a⟩ := Finset.mem_biUnion.mp hx2
        obtain ⟨_, _, h2b⟩ := Finset.mem_biUnion.mp h2a
        obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2b
        simp only [Prod.mk.injEq, true_and] at he
        exact hne he.1.symm
    · intro a₁ _ a₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, h1a⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨_, _, h1b⟩ := Finset.mem_biUnion.mp h1a
      obtain ⟨_, _, h1c⟩ := Finset.mem_biUnion.mp h1b
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1c
      obtain ⟨_, _, h2a⟩ := Finset.mem_biUnion.mp hx2
      obtain ⟨_, _, h2b⟩ := Finset.mem_biUnion.mp h2a
      obtain ⟨_, _, h2c⟩ := Finset.mem_biUnion.mp h2b
      obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2c
      simp only [Prod.mk.injEq] at he
      exact hne he.1.1.symm
  let pathOf : ((ℕ × ℕ) × (ℕ × (Finset ℕ × List Bool))) → List ℕ :=
    fun ⟨⟨a, _⟩, ⟨l, ⟨I_in, σ⟩⟩⟩ ↦
      l :: buildAltPath (outerList l a) (I_in.sort (· ≤ ·)) σ ++ [l + (m - a) + 1]
  have hpath_surr : ∀ θ ∈ ParamSet,
      IsSurroundingPolygonSeq (pseudotriangleSet n) (apexPt n :: (pathOf θ).map parabolaPt) ∧
      (pathOf θ).head? = some θ.2.1 ∧
      (pathOf θ).getLast? = some (θ.2.1 + (m - θ.1.1) + 1) ∧
      θ.2.1 < θ.2.1 + (m - θ.1.1) + 1 ∧
      (pathOf θ).tail.dropLast.map (fun x ↦
        decide (x < θ.2.1 ∨ θ.2.1 + (m - θ.1.1) + 1 < x)) = θ.2.2.2 ∧
      (pathOf θ).toFinset.filter
        (fun x ↦ θ.2.1 < x ∧ x < θ.2.1 + (m - θ.1.1) + 1) = θ.2.2.1 := by
    rintro ⟨⟨a, b⟩, ⟨l, ⟨I_in, σ⟩⟩⟩ hθ
    simp only [ParamSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.mem_image] at hθ
    obtain ⟨a', ha', b', hb', l', hl', I', ⟨hI'_sub, hI'_card⟩, σ', ⟨A, ⟨hA_sub, hA_card⟩, rfl⟩,
      heq⟩ := hθ
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, ⟨rfl, hσ_eq⟩⟩⟩ : (a = a' ∧ b = b') ∧ l = l' ∧ I_in = I' ∧
        σ = (List.range (a' + b')).map (fun j ↦ decide (j ∈ A)) := by simpa using heq.symm
    let i₁ := l
    let i₂ := l + (m - a) + 1
    have hi12 : i₁ < i₂ := by dsimp only [i₁, i₂]; omega
    have hi2_lt : i₂ < n - 1 := by dsimp only [i₂, m]; omega
    have hσ_t : σ.count true = a := by
      have hcnt : ∀ N : ℕ, ((List.range N).map (fun j ↦ decide (j ∈ A))).count true =
          ((Finset.range N).filter (fun j ↦ j ∈ A)).card := by
        intro N; induction N with
        | zero => simp
        | succ N ih =>
            rw [List.range_succ, List.map_append, List.map_singleton, List.count_append, ih,
              Finset.range_add_one, Finset.filter_insert]
            by_cases hN : N ∈ A
            · simp [hN, Finset.card_insert_of_notMem]
            · simp [hN]
      rw [hσ_eq, hcnt, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA_sub, hA_card]
    have hσ_f : σ.count false = b := by
      have hsum : ∀ s : List Bool, s.count true + s.count false = s.length := fun s ↦ by
        induction s with
        | nil => simp
        | cons x xs ih =>
            cases x <;>
              simp only [List.count_cons, beq_self_eq_true, beq_iff_eq, Bool.true_eq_false,
                Bool.false_eq_true, ↓reduceIte, add_zero, List.length_cons] <;> omega
      have hsum' := hsum σ
      have hlen : σ.length = a + b := by rw [hσ_eq]; simp
      omega
    let oL := (List.range l).reverse
    let oR := (List.range (a - l)).map (fun t ↦ m + 1 - t)
    have hoL_pw : oL.Pairwise (· > ·) := by
      dsimp only [oL]; rw [List.pairwise_reverse]
      exact List.pairwise_lt_range
    have hoL_rng : ∀ x ∈ oL, x < i₁ := fun x hx ↦ by
      dsimp only [oL] at hx; rw [List.mem_reverse, List.mem_range] at hx; exact hx
    have hoR_pw : oR.Pairwise (· > ·) := by
      dsimp only [oR]; rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {x y} hx hy hlt ↦ ?_) List.pairwise_lt_range
      rw [List.mem_range] at hx hy; dsimp only [m] at *; omega
    have hoR_rng : ∀ x ∈ oR, i₂ < x := fun x hx ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at ht; dsimp only [i₂, m] at *; omega
    have hOut_len : (outerList l a).length = a := by
      dsimp only [outerList]; simp; omega
    let inL := I_in.sort (· ≤ ·)
    have hinL_len : inL.length = b := by dsimp only [inL]; rw [Finset.length_sort, hI'_card]
    have hinL_pw : inL.Pairwise (· < ·) :=
      (List.pairwise_and_iff.mpr ⟨Finset.pairwise_sort I_in (· ≤ ·),
        Finset.sort_nodup I_in (· ≤ ·)⟩).imp (fun h ↦ lt_of_le_of_ne h.1 h.2)
    have hinL_mem : ∀ x, x ∈ inL ↔ x ∈ I_in := fun x ↦ Finset.mem_sort (· ≤ ·)
    have hinL_rng : ∀ x ∈ inL, i₁ < x ∧ x < i₂ := fun x hx ↦
      Finset.mem_Ioo.mp (hI'_sub ((hinL_mem x).mp hx))
    have hham := isParabolaHamPath_of_alt_step i₁ i₂ hi12 σ i₁ (outerList l a) inL
      (by omega) (by omega) hinL_pw hinL_rng
      ⟨oL, oR, rfl, hoL_pw, hoL_rng, hoR_pw, hoR_rng⟩
      (Or.inl ⟨le_rfl, hi12, fun x hx ↦ (hinL_rng x hx).1⟩)
    let p := pathOf ((a, b), (l, (I_in, σ)))
    have hp_eq : p = i₁ :: buildAltPath (outerList l a) inL σ ++ [i₂] := rfl
    have hp_build_tf : (buildAltPath (outerList l a) inL σ).toFinset =
        (outerList l a).toFinset ∪ I_in := by
      have hgen : ∀ (o i : List ℕ) (bs₀ : List Bool),
          bs₀.count true = o.length → bs₀.count false = i.length →
          (buildAltPath o i bs₀).toFinset = o.toFinset ∪ i.toFinset := by
        intro o i bs₀; induction bs₀ generalizing o i with
        | nil =>
            intro h1 h2
            have ho0 : o = [] := List.length_eq_zero_iff.mp (by simpa using h1.symm)
            have hi0 : i = [] := List.length_eq_zero_iff.mp (by simpa using h2.symm)
            subst ho0; subst hi0; simp [buildAltPath]
        | cons b₀ bs₁ ihb =>
            intro h1 h2
            cases b₀ with
            | true =>
                cases o with
                | nil => simp at h1
                | cons o₀ os =>
                    simp only [List.count_cons, beq_self_eq_true, beq_iff_eq,
                      Bool.true_eq_false, ↓reduceIte, add_zero, List.length_cons] at h1 h2
                    simp only [buildAltPath, List.toFinset_cons, ihb os i (by omega) (by omega)]
                    ext z; simp
            | false =>
                cases i with
                | nil => simp at h2
                | cons i₀ is =>
                    simp only [List.count_cons, beq_self_eq_true, beq_iff_eq,
                      Bool.false_eq_true, ↓reduceIte, add_zero, List.length_cons] at h1 h2
                    simp only [buildAltPath, List.toFinset_cons, ihb o is (by omega) (by omega)]
                    ext z; simp
      rw [hgen _ _ _ (by omega) (by omega)]
      congr 1; ext z; rw [List.mem_toFinset, hinL_mem]
    have hp_tf_sub : p.toFinset ⊆ Finset.range (n - 1) := by
      intro x hx
      simp only [hp_eq, List.cons_append, List.mem_toFinset, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hb | rfl
      · exact Finset.mem_range.mpr (by omega)
      · rcases Finset.mem_union.mp (hp_build_tf ▸ List.mem_toFinset.mpr hb) with ho | hi
        · rcases List.mem_append.mp (List.mem_toFinset.mp ho) with h1 | h2
          · exact Finset.mem_range.mpr (by have := hoL_rng x h1; omega)
          · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
            exact Finset.mem_range.mpr (by dsimp only [m]; omega)
        · exact Finset.mem_range.mpr (by have := Finset.mem_Ioo.mp (hI'_sub hi); omega)
      · exact Finset.mem_range.mpr hi2_lt
    have hp_card2 : 2 ≤ p.toFinset.card := Finset.one_lt_card.mpr
      ⟨i₁, by simp [hp_eq], i₂, by simp [hp_eq], hi12.ne⟩
    have hsimp := isSimplePolygonSeq_apex_cons hn hp_tf_sub hp_card2 hham
    have hsurr : IsSurroundingPolygonSeq (pseudotriangleSet n) (apexPt n :: p.map parabolaPt) := by
      refine isSurroundingPolygonSeq_iff.mpr ⟨hsimp, fun z hz ↦ ?_⟩
      rcases Finset.mem_insert.mp (pseudotriangleSet_eq n ▸ Finset.mem_coe.mp hz) with rfl | hzP
      · have hbd : apexPt n ∈ (polyOfList (apexPt n :: p.map parabolaPt)).boundary ℝ := by
          simp only [Polygon.boundary, Set.mem_iUnion, polyOfList_edgeSet_eq_segment]
          exact ⟨⟨0, by simp⟩, by rw [polyOfList_apply]; exact left_mem_segment ℝ _ _⟩
        exact mem_polygonFilledHull_iff.mpr (TauCeti.subset_filledHull ⟨_, hbd, rfl⟩)
      · obtain ⟨k, hk_lt, rfl⟩ := mem_parabolaSet_iff.mp hzP
        by_cases hk_mid : i₁ < k ∧ k < i₂
        · have hp_0 : p[0]'(by simp [hp_eq]) = i₁ := rfl
          have hp_last : p[p.length - 1]'(by simp [hp_eq]) = i₂ := by
            have hgl : p.getLast (by simp [hp_eq]) = i₂ := by simp [hp_eq]
            rw [← List.getLast_eq_getElem (by simp [hp_eq])]; exact hgl
          exact parabolaPt_mem_polygonFilledHull_apex_cons hn hp_tf_sub hp_card2 hham
            (by rw [hp_0, hp_last]; exact hi12) hk_lt (by rw [hp_0]; exact hk_mid.1)
            (by rw [hp_last]; exact hk_mid.2)
        · have hk_p : k ∈ p := by
            by_cases hk1 : k = i₁
            · rw [hk1, hp_eq]; simp
            by_cases hk2 : k = i₂
            · rw [hk2, hp_eq]; simp
            have hk_out : k ∈ outerList l a := by
              dsimp only [outerList]; rw [List.mem_append]
              by_cases hkl : k < l
              · left; rw [List.mem_reverse, List.mem_range]; exact hkl
              · right; rw [List.mem_map]
                refine ⟨m + 1 - k, List.mem_range.mpr (by dsimp only [i₁, i₂, m] at *; omega), ?_⟩
                dsimp only [i₁, i₂, m] at *; omega
            rw [hp_eq]; simp only [List.cons_append, List.mem_cons, List.mem_append]
            right; left
            exact List.mem_toFinset.mp (hp_build_tf.symm ▸ Finset.mem_union_left _
              (List.mem_toFinset.mpr hk_out))
          obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem
            (List.mem_cons_of_mem (apexPt n) (List.mem_map_of_mem hk_p))
          have hbd : parabolaPt k ∈ (polyOfList (apexPt n :: p.map parabolaPt)).boundary ℝ := by
            simp only [Polygon.boundary, Set.mem_iUnion, polyOfList_edgeSet_eq_segment]
            exact ⟨⟨idx, hidx⟩, by rw [polyOfList_apply, hidx_eq]; exact left_mem_segment ℝ _ _⟩
          exact mem_polygonFilledHull_iff.mpr (TauCeti.subset_filledHull ⟨_, hbd, rfl⟩)
    refine ⟨hsurr, rfl, ?_, hi12, ?_, ?_⟩
    · change p.getLast? = some i₂; rw [hp_eq]; exact List.getLast?_concat
    · have hmap_rec : ∀ (o i : List ℕ) (bs₀ : List Bool),
          bs₀.count true = o.length → bs₀.count false = i.length →
          (∀ x ∈ o, x < i₁ ∨ i₂ < x) → (∀ x ∈ i, i₁ < x ∧ x < i₂) →
          (buildAltPath o i bs₀).map (fun x ↦ decide (x < i₁ ∨ i₂ < x)) = bs₀ := by
        intro o i bs₀; induction bs₀ generalizing o i with
        | nil => intro _ _ _ _; rfl
        | cons b₀ bs₁ ihb =>
            intro h1 h2 ho hi
            cases b₀ with
            | true =>
                cases o with
                | nil => simp at h1
                | cons o₀ os =>
                    simp only [List.count_cons, beq_self_eq_true, beq_iff_eq,
                      Bool.true_eq_false, ↓reduceIte, add_zero, List.length_cons] at h1 h2
                    simp only [buildAltPath, List.map_cons,
                      decide_eq_true (ho o₀ (by simp)),
                      ihb os i (by omega) (by omega) (fun x hx ↦ ho x (by simp [hx])) hi]
            | false =>
                cases i with
                | nil => simp at h2
                | cons i₀ is =>
                    simp only [List.count_cons, beq_self_eq_true, beq_iff_eq,
                      Bool.false_eq_true, ↓reduceIte, add_zero, List.length_cons] at h1 h2
                    have hnot : ¬ (i₀ < i₁ ∨ i₂ < i₀) := by have := hi i₀ (by simp); omega
                    simp only [buildAltPath, List.map_cons, decide_eq_false hnot,
                      ihb o is (by omega) (by omega) ho (fun x hx ↦ hi x (by simp [hx]))]
      have htl_drop : p.tail.dropLast = buildAltPath (outerList l a) inL σ := by
        simp [hp_eq]
      rw [htl_drop]
      exact hmap_rec _ _ _ (by omega) (by omega)
        (fun x hx ↦ by
          rcases List.mem_append.mp hx with h1 | h2
          · exact Or.inl (hoL_rng x h1)
          · exact Or.inr (hoR_rng x h2))
        hinL_rng
    · change (p.toFinset.filter (fun x ↦ i₁ < x ∧ x < i₂)) = I_in
      ext x; simp only [Finset.mem_filter, List.mem_toFinset, hp_eq, List.cons_append,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      rw [← List.mem_toFinset, hp_build_tf, Finset.mem_union, List.mem_toFinset]
      constructor
      · rintro ⟨rfl | (ho | hi) | rfl, h1, h2⟩
        · omega
        · rcases List.mem_append.mp ho with hL | hR
          · have := hoL_rng x hL; omega
          · have := hoR_rng x hR; omega
        · exact hi
        · omega
      · intro hxI; exact ⟨Or.inr (Or.inl (Or.inr hxI)), Finset.mem_Ioo.mp (hI'_sub hxI)⟩
  let φ : {θ // θ ∈ ParamSet} → SurroundingPolygon (pseudotriangleSet n) := fun ⟨θ, hθ⟩ ↦
    SurroundingPolygon.mk (apexPt n :: (pathOf θ).map parabolaPt) (hpath_surr θ hθ).1
  have hφ_inj : Function.Injective φ := by
    rintro ⟨θ₁, hθ₁⟩ ⟨θ₂, hθ₂⟩ hEq
    apply Subtype.ext
    have hsp₁ := hpath_surr θ₁ hθ₁
    have hsp₂ := hpath_surr θ₂ hθ₂
    have hrot_or := (SurroundingPolygon.mk_eq_mk_iff hsp₁.1 hsp₂.1).mp hEq
    have hA_not : ∀ l : List ℕ, apexPt n ∉ l.map parabolaPt := fun l hm ↦ by
      obtain ⟨k, _, hk⟩ := List.mem_map.mp hm
      exact apexPt_ne_parabolaPt (by omega) k hk.symm
    have hrot_head : ∀ {a b : List (EuclideanSpace ℝ (Fin 2))},
        apexPt n ∉ a → apexPt n ∉ b → (apexPt n :: a).IsRotated (apexPt n :: b) → a = b := by
      intro a b ha hb ⟨d, hd⟩
      have h0 : (apexPt n :: a)[d % (apexPt n :: a).length]'(Nat.mod_lt _ (by simp)) =
          apexPt n := by
        have := congrArg (fun l ↦ l[0]?) hd
        rw [List.getElem?_eq_getElem (by rw [List.length_rotate]; simp),
          List.getElem?_eq_getElem (by simp), List.getElem_rotate, Nat.zero_add,
          List.getElem_cons_zero, Option.some.injEq] at this
        exact this
      have hd0 : d % (apexPt n :: a).length = 0 := by
        by_contra hne
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
        have hlt : d % (apexPt n :: a).length < (apexPt n :: a).length := Nat.mod_lt _ (by simp)
        have h0' : (apexPt n :: a)[k.succ]'(by omega) = apexPt n := by simpa only [hk] using h0
        simp only [List.getElem_cons_succ] at h0'
        simp only [List.length_cons] at hlt hk
        exact ha (h0' ▸ List.getElem_mem (by omega))
      rw [← List.rotate_mod, hd0, List.rotate_zero] at hd
      exact (List.cons.inj hd).2
    have hp_eq : pathOf θ₁ = pathOf θ₂ := by
      rcases hrot_or with h | hrev
      · exact List.map_injective_iff.mpr parabolaPt_injective
          (hrot_head (hA_not _) (hA_not _) h)
      · exfalso
        have hrot_rev : (apexPt n :: (pathOf θ₂).map parabolaPt).reverse.IsRotated
            (apexPt n :: ((pathOf θ₂).map parabolaPt).reverse) := by
          rw [List.reverse_cons]
          exact ⟨((pathOf θ₂).map parabolaPt).reverse.length,
            by rw [List.rotate_append_length_eq]; rfl⟩
        have hrev' : pathOf θ₁ = (pathOf θ₂).reverse :=
          List.map_injective_iff.mpr parabolaPt_injective
            (by rw [← List.map_reverse] at hrot_rev
                exact hrot_head (hA_not _) (hA_not _) (hrev.trans hrot_rev))
        have h1 := hsp₁.2.1; have h2 := hsp₁.2.2.1
        rw [hrev', List.head?_reverse, hsp₂.2.2.1, Option.some.injEq] at h1
        rw [hrev', List.getLast?_reverse, hsp₂.2.1, Option.some.injEq] at h2
        omega
    have hl_eq : θ₁.2.1 = θ₂.2.1 :=
      Option.some.inj (hsp₁.2.1.symm.trans ((congrArg List.head? hp_eq).trans hsp₂.2.1))
    have hi2_eq : θ₁.2.1 + (m - θ₁.1.1) + 1 = θ₂.2.1 + (m - θ₂.1.1) + 1 :=
      Option.some.inj (hsp₁.2.2.1.symm.trans ((congrArg List.getLast? hp_eq).trans hsp₂.2.2.1))
    have ha1_le : θ₁.1.1 ≤ m := by
      simp only [ParamSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hθ₁
      obtain ⟨a', ha', _, _, _, _, _, _, _, _, he⟩ := hθ₁
      have : a' = θ₁.1.1 := by simpa using congrArg (fun z ↦ z.1.1) he
      omega
    have ha2_le : θ₂.1.1 ≤ m := by
      simp only [ParamSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hθ₂
      obtain ⟨a', ha', _, _, _, _, _, _, _, _, he⟩ := hθ₂
      have : a' = θ₂.1.1 := by simpa using congrArg (fun z ↦ z.1.1) he
      omega
    have ha_eq : θ₁.1.1 = θ₂.1.1 := by omega
    have hσ_eq : θ₁.2.2.2 = θ₂.2.2.2 := by
      rw [← hsp₁.2.2.2.2.1, ← hsp₂.2.2.2.2.1, hp_eq, hl_eq, ha_eq]
    have hI_eq : θ₁.2.2.1 = θ₂.2.2.1 := by
      rw [← hsp₁.2.2.2.2.2, ← hsp₂.2.2.2.2.2, hp_eq, hl_eq, ha_eq]
    have hb_eq : θ₁.1.2 = θ₂.1.2 := by
      have hb1 : θ₁.2.2.1.card = θ₁.1.2 := by
        simp only [ParamSet, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image] at hθ₁
        obtain ⟨_, _, b', _, _, _, I', ⟨_, hI'⟩, _, _, he⟩ := hθ₁
        have h1' : I' = θ₁.2.2.1 := by simpa using congrArg (fun z ↦ z.2.2.1) he
        have h2' : b' = θ₁.1.2 := by simpa using congrArg (fun z ↦ z.1.2) he
        rw [← h1', ← h2', hI']
      have hb2 : θ₂.2.2.1.card = θ₂.1.2 := by
        simp only [ParamSet, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image] at hθ₂
        obtain ⟨_, _, b', _, _, _, I', ⟨_, hI'⟩, _, _, he⟩ := hθ₂
        have h1' : I' = θ₂.2.2.1 := by simpa using congrArg (fun z ↦ z.2.2.1) he
        have h2' : b' = θ₂.1.2 := by simpa using congrArg (fun z ↦ z.1.2) he
        rw [← h1', ← h2', hI']
      rw [← hb1, ← hb2, hI_eq]
    rcases θ₁ with ⟨⟨a₁, b₁⟩, ⟨l₁, ⟨I₁, σ₁⟩⟩⟩
    rcases θ₂ with ⟨⟨a₂, b₂⟩, ⟨l₂, ⟨I₂, σ₂⟩⟩⟩
    dsimp only at ha_eq hb_eq hl_eq hI_eq hσ_eq
    subst ha_eq; subst hb_eq; subst hl_eq; subst hI_eq; subst hσ_eq; rfl
  rw [← hParam_card, numSurroundingPolygons_eq]
  have h1 := Nat.card_le_card_of_injective φ hφ_inj
  simpa [Nat.card_coe_set_eq] using h1

/-! ### 2. Chu–Vandermonde, Fibonacci Identity, and Theorem 5.2 -/

/-- Hockey-stick identity:
`∑ k ∈ range (M + 1), choose (p + k) p = choose (p + M + 1) (p + 1)`. -/
private theorem sum_choose_hockey_stick (p M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), Nat.choose (p + k) p = Nat.choose (p + M + 1) (p + 1) := by
  induction M with
  | zero => simp [Nat.choose_self]
  | succ M ih =>
      rw [Finset.sum_range_succ, ih, show p + (M + 1) = p + M + 1 by omega,
        add_comm, ← Nat.choose_succ_succ]

/-- Dual Chu–Vandermonde identity:
`∑ k ∈ range (M + 1), choose (p + k) p * choose (q + M - k) q = choose (p + q + M + 1) (p + q + 1)`.
-/
private theorem sum_choose_dual_vandermonde (p q M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), Nat.choose (p + k) p * Nat.choose (q + M - k) q =
      Nat.choose (p + q + M + 1) (p + q + 1) := by
  induction q generalizing M with
  | zero =>
      simp only [Nat.choose_zero_right, mul_one, add_zero]
      exact sum_choose_hockey_stick p M
  | succ q ih_q =>
      induction M with
      | zero => simp [Nat.choose_self]
      | succ M ih_M =>
          rw [Finset.sum_range_succ]
          have hsplit : ∀ k ∈ Finset.range (M + 1),
              Nat.choose (p + k) p * Nat.choose (q + 1 + (M + 1) - k) (q + 1) =
                Nat.choose (p + k) p * Nat.choose (q + 1 + M - k) (q + 1) +
                Nat.choose (p + k) p * Nat.choose (q + (M + 1) - k) q := by
            intro k hk
            have hk' := Finset.mem_range.mp hk
            have h1 : q + 1 + (M + 1) - k = (q + 1 + M - k) + 1 := by omega
            have h2 : q + 1 + M - k = q + (M + 1) - k := by omega
            rw [h1, Nat.choose_succ_succ, h2, mul_add]; ring
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih_M, add_assoc]
          have hlast : Nat.choose (p + (M + 1)) p *
                Nat.choose (q + 1 + (M + 1) - (M + 1)) (q + 1) =
              Nat.choose (p + (M + 1)) p * Nat.choose (q + (M + 1) - (M + 1)) q := by
            rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.choose_self, Nat.choose_self]
          rw [hlast, ← Finset.sum_range_succ
            (fun k ↦ Nat.choose (p + k) p * Nat.choose (q + (M + 1) - k) q), ih_q (M + 1)]
          have heq1 : p + (q + 1) + M + 1 = p + q + (M + 1) + 1 := by omega
          have heq2 : p + (q + 1) + (M + 1) + 1 = (p + q + (M + 1) + 1) + 1 := by omega
          rw [heq1, heq2, show p + (q + 1) + 1 = (p + q + 1) + 1 by omega,
            add_comm, ← Nat.choose_succ_succ]

/-- Diagonal Pascal-triangle sum equals Fibonacci numbers:
`∑ j ∈ range (n + 1), choose (n - j) j = Nat.fib (n + 1)`. -/
private theorem sum_choose_diag_eq_fib : ∀ n : ℕ,
    ∑ j ∈ Finset.range (n + 1), Nat.choose (n - j) j = Nat.fib (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      match n with
      | 0 => simp
      | 1 => simp [Finset.sum_range_succ]
      | n + 2 =>
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, Nat.choose_zero_right]
          have hstep : ∀ j ∈ Finset.range (n + 2),
              Nat.choose (n + 2 - (j + 1)) (j + 1) =
                Nat.choose (n + 1 - (j + 1)) (j + 1) + Nat.choose (n - j) j := by
            intro j hk
            have hj := Finset.mem_range.mp hk
            by_cases hlast : j = n + 1
            · subst hlast; simp [Nat.choose_eq_zero_of_lt (by omega : 0 < n + 1)]
            · have h1 : n + 2 - (j + 1) = (n - j) + 1 := by omega
              have h2 : n + 1 - (j + 1) = n - j := by omega
              rw [h1, Nat.choose_succ_succ, h2, add_comm]
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
          have h1 : ∑ j ∈ Finset.range (n + 2), Nat.choose (n + 1 - (j + 1)) (j + 1) + 1 =
              Nat.fib (n + 2) := by
            rw [Finset.sum_range_succ, Nat.sub_eq_zero_of_le (by omega),
              Nat.choose_eq_zero_of_lt (by omega), add_zero]
            have := ih (n + 1) (by omega)
            rw [Finset.sum_range_succ'] at this
            simpa using this
          have h2 : ∑ j ∈ Finset.range (n + 2), Nat.choose (n - j) j = Nat.fib (n + 1) := by
            rw [Finset.sum_range_succ, Nat.sub_eq_zero_of_le (by omega),
              Nat.choose_eq_zero_of_lt (by omega), add_zero]
            exact ih n (by omega)
          rw [Nat.fib_add_two]; linarith

/-- Fibonacci lower bound on `#surround(pseudotriangleSet n)` for `4 ≤ n`:
`Nat.fib (2 * (n - 3) + 2) ≤ numSurroundingPolygons (pseudotriangleSet n)`. -/
theorem fib_le_numSurroundingPolygons_pseudotriangleSet {n : ℕ} (hn : 4 ≤ n) :
    Nat.fib (2 * (n - 3) + 2) ≤ numSurroundingPolygons (pseudotriangleSet n) := by
  let m := n - 3
  have h1 := sum_choose_le_numSurroundingPolygons_pseudotriangleSet hn
  have hdrop : ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m - a + 1),
        Nat.choose (a + b) b * Nat.choose (m - a) b ≤
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m - a + 1),
        (a + 1) * Nat.choose (a + b) a * Nat.choose (m - a) b := by
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    rw [Nat.choose_symm_add]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
  have hswap : ∑ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m - b + 1),
        Nat.choose (a + b) b * Nat.choose (m - a) b =
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m - a + 1),
        Nat.choose (a + b) b * Nat.choose (m - a) b := by
    let S := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
      (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ m)
    have hL : ∑ p ∈ S, Nat.choose (p.1 + p.2) p.2 * Nat.choose (m - p.1) p.2 =
        ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m - a + 1),
          Nat.choose (a + b) b * Nat.choose (m - a) b := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (m + 1)) (g := Prod.fst)
        (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha' := Finset.mem_range.mp ha
      refine Finset.sum_nbij Prod.snd (fun p hp ↦ ?_) (fun x hx y hy h ↦ ?_)
        (fun b hb ↦ ?_) (fun p hp ↦ ?_)
      · have h1' := Finset.mem_filter.mp hp
        have h2' := Finset.mem_filter.mp h1'.1
        exact Finset.mem_range.mpr (by omega)
      · have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        exact Prod.ext (hx'.trans hy'.symm) h
      · have hb' := Finset.mem_range.mp (Finset.mem_coe.mp hb)
        exact ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_range.mpr (by omega)⟩,
            by omega⟩, rfl⟩), rfl⟩
      · have h1' := (Finset.mem_filter.mp hp).2; rw [h1']
    have hR : ∑ p ∈ S, Nat.choose (p.1 + p.2) p.2 * Nat.choose (m - p.1) p.2 =
        ∑ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m - b + 1),
          Nat.choose (a + b) b * Nat.choose (m - a) b := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (m + 1)) (g := Prod.snd)
        (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb' := Finset.mem_range.mp hb
      refine Finset.sum_nbij Prod.fst (fun p hp ↦ ?_) (fun x hx y hy h ↦ ?_)
        (fun a ha ↦ ?_) (fun p hp ↦ ?_)
      · have h1' := Finset.mem_filter.mp hp
        have h2' := Finset.mem_filter.mp h1'.1
        exact Finset.mem_range.mpr (by omega)
      · have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        exact Prod.ext h (hx'.trans hy'.symm)
      · have ha' := Finset.mem_range.mp (Finset.mem_coe.mp ha)
        exact ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hb⟩,
            by omega⟩, rfl⟩), rfl⟩
      · have h1' := (Finset.mem_filter.mp hp).2; rw [h1']
    exact hR.symm.trans hL
  have hfib_eq : ∑ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (m - b + 1),
      Nat.choose (a + b) b * Nat.choose (m - a) b = Nat.fib (2 * m + 2) := by
    have hinner : ∀ b ∈ Finset.range (m + 1),
        ∑ a ∈ Finset.range (m - b + 1), Nat.choose (a + b) b * Nat.choose (m - a) b =
          Nat.choose (m + b + 1) (2 * b + 1) := by
      intro b hb
      have hb' := Finset.mem_range.mp hb
      have hdv := sum_choose_dual_vandermonde b b (m - b)
      rw [show b + b + (m - b) + 1 = m + b + 1 by omega,
        show b + b + 1 = 2 * b + 1 by omega] at hdv
      rw [← hdv]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha' := Finset.mem_range.mp ha
      rw [add_comm a b, show b + (m - b) - a = m - a by omega]
    rw [Finset.sum_congr rfl hinner]
    have hsymm : ∑ b ∈ Finset.range (m + 1), Nat.choose (m + b + 1) (2 * b + 1) =
        ∑ j ∈ Finset.range (m + 1), Nat.choose (2 * m + 1 - j) j := by
      refine Finset.sum_nbij (fun b ↦ m - b) (fun b hb ↦ by
          have := Finset.mem_range.mp hb; exact Finset.mem_range.mpr (by omega))
        (fun a ha b hb h ↦ by
          have := Finset.mem_range.mp (Finset.mem_coe.mp ha)
          have := Finset.mem_range.mp (Finset.mem_coe.mp hb); dsimp only at h; omega)
        (fun j hj ↦ by
          have := Finset.mem_range.mp (Finset.mem_coe.mp hj)
          exact ⟨m - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
            by dsimp only; omega⟩)
        (fun b hb ↦ by
          have hb' := Finset.mem_range.mp hb
          rw [show 2 * m + 1 - (m - b) = m + b + 1 by omega,
            ← Nat.choose_symm (by omega : 2 * b + 1 ≤ m + b + 1),
            show m + b + 1 - (2 * b + 1) = m - b by omega])
    rw [hsymm]
    have hext : ∑ j ∈ Finset.range (m + 1), Nat.choose (2 * m + 1 - j) j =
        ∑ j ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1 - j) j := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot ↦ ?_
      rw [Finset.mem_range] at hj hnot
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hext, sum_choose_diag_eq_fib (2 * m + 1)]
  exact (hfib_eq.symm.trans hswap).le.trans (hdrop.trans h1)

/-- Elementary Binet identity `(Nat.fib k : ℝ) * √5 = φ ^ k - ψ ^ k`. -/
private theorem fib_mul_sqrt5_eq (k : ℕ) :
    (Nat.fib k : ℝ) * Real.sqrt 5 =
      ((1 + Real.sqrt 5) / 2) ^ k - ((1 - Real.sqrt 5) / 2) ^ k := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let ψ : ℝ := (1 - Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ2 : φ ^ 2 = φ + 1 := by dsimp only [φ]; linear_combination hsq5 / 4
  have hψ2 : ψ ^ 2 = ψ + 1 := by dsimp only [ψ]; linear_combination hsq5 / 4
  change (Nat.fib k : ℝ) * Real.sqrt 5 = φ ^ k - ψ ^ k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      match k with
      | 0 => simp
      | 1 => dsimp only [φ, ψ]; simp; ring
      | k + 2 =>
          rw [Nat.fib_add_two, Nat.cast_add, add_mul, ih k (by omega), ih (k + 1) (by omega)]
          simp only [pow_add, pow_one, hφ2, hψ2]
          ring

/-- Elementary lower bound `((φ + 1) ^ m) / √5 ≤ Nat.fib (2 * m + 2)` where
`φ = (1 + √5) / 2`. -/
private theorem phi_add_one_pow_div_sqrt5_le_fib (m : ℕ) :
    (((1 + Real.sqrt 5) / 2 + 1) ^ m) / Real.sqrt 5 ≤ (Nat.fib (2 * m + 2) : ℝ) := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let ψ : ℝ := (1 - Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_gt2 : (2 : ℝ) < Real.sqrt 5 := by nlinarith
  have hsqrt5_lt3 : Real.sqrt 5 < 3 := by nlinarith
  have hφ2 : φ ^ 2 = φ + 1 := by dsimp only [φ]; linear_combination hsq5 / 4
  have hφ1_gt2 : (2 : ℝ) < φ + 1 := by dsimp only [φ]; linarith
  have hψ_abs : |ψ| < 1 := by
    rw [abs_lt]; dsimp only [ψ]; constructor <;> linarith
  have hψ_pow_le1 : ψ ^ (2 * m + 2) ≤ 1 := by
    calc ψ ^ (2 * m + 2) ≤ |ψ ^ (2 * m + 2)| := le_abs_self _
      _ = |ψ| ^ (2 * m + 2) := abs_pow ψ _
      _ ≤ 1 ^ (2 * m + 2) := pow_le_pow_left₀ (abs_nonneg ψ) hψ_abs.le _
      _ = 1 := one_pow _
  have hbinet := fib_mul_sqrt5_eq (2 * m + 2)
  have hφ_pow : φ ^ (2 * m + 2) = (φ + 1) ^ (m + 1) := by
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, hφ2]
  have h1_le_pow : (1 : ℝ) ≤ (φ + 1) ^ m := one_le_pow₀ (by linarith)
  have hge : (φ + 1) ^ m ≤ φ ^ (2 * m + 2) - ψ ^ (2 * m + 2) := by
    rw [hφ_pow, pow_succ]; nlinarith
  rw [div_le_iff₀ hsqrt5_pos]
  exact hge.trans_eq hbinet.symm

/-- **Theorem 5.2** (Section 5, L631–635): Letting `φ = (1 + √5) / 2` (so `φ + 1 = (3 + √5) / 2`),
for every `ε > 0` and every `N : ℕ`, there exists a finite planar point set `S` of cardinality
`≥ N` such that
$$\#\mathrm{surround}(S) \ge \#\mathrm{poly}(S)^{\log_2(\varphi + 1) - \varepsilon}$$
and both `#poly(S)` and `#surround(S)` grow exponentially in `|S|`. -/
theorem exists_surrounding_ge_poly_pow_log2_phi_add_one (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
      N ≤ S.card ∧
      (2 : ℝ) ^ (S.card - 4) ≤ (numPolygonalizations S : ℝ) ∧
      (φ + 1) ^ (S.card - 3) / Real.sqrt 5 ≤ (numSurroundingPolygons S : ℝ) ∧
      (numPolygonalizations S : ℝ) ^ (Real.log (φ + 1) / Real.log 2 - ε) ≤
        (numSurroundingPolygons S : ℝ) := by
  intro φ
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_gt2 : (2 : ℝ) < Real.sqrt 5 := by nlinarith
  have hφ1_gt2 : (2 : ℝ) < φ + 1 := by dsimp only [φ]; linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogφ1_pos : (0 : ℝ) < Real.log (φ + 1) := Real.log_pos (by linarith)
  let α : ℝ := Real.log (φ + 1) / Real.log 2 - ε
  let δ : ℝ := ε * Real.log 2 / (2 * (|α| + 2))
  have hδ_pos : 0 < δ := div_pos (mul_pos hε hlog2_pos) (by positivity)
  let B : ℝ := (|α| + 2) * (Real.log (1 / δ) + 1) + Real.log (Real.sqrt 5) +
    4 * |α| * Real.log 2 + 3 * Real.log (φ + 1)
  obtain ⟨M, hM⟩ := exists_nat_gt (B / (ε * Real.log 2 / 2))
  let n : ℕ := max (max N 5) M
  have hn5 : 5 ≤ n := le_trans (le_max_right N 5) (le_max_left _ M)
  have hnN : N ≤ n := le_trans (le_max_left N 5) (le_max_left _ M)
  have hnM : M ≤ n := le_max_right _ M
  have hpoly_eq : (numPolygonalizations (pseudotriangleSet n) : ℝ) =
      ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 4) := by
    rw [numPolygonalizations_pseudotriangleSet (by omega)]; push_cast; rfl
  have hsurr_ge : (φ + 1) ^ (n - 3) / Real.sqrt 5 ≤
      (numSurroundingPolygons (pseudotriangleSet n) : ℝ) :=
    (phi_add_one_pow_div_sqrt5_le_fib (n - 3)).trans
      (by exact_mod_cast fib_le_numSurroundingPolygons_pseudotriangleSet (n := n) (by omega))
  refine ⟨pseudotriangleSet n, by rw [card_pseudotriangleSet (by omega)]; exact hnN, ?_, ?_, ?_⟩
  · rw [card_pseudotriangleSet (by omega), numPolygonalizations_pseudotriangleSet (by omega)]
    have h1 : 2 ^ (n - 4) ≤ (n - 1) * 2 ^ (n - 4) := Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast h1
  · rw [card_pseudotriangleSet (by omega)]; exact hsurr_ge
  · have hpoly_pos : 0 < (numPolygonalizations (pseudotriangleSet n) : ℝ) := by
      rw [hpoly_eq]
      have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      positivity
    have hsurr_pos : 0 < (numSurroundingPolygons (pseudotriangleSet n) : ℝ) :=
      lt_of_lt_of_le (div_pos (pow_pos (by linarith) _) hsqrt5_pos) hsurr_ge
    rw [← Real.exp_log hsurr_pos, Real.rpow_def_of_pos hpoly_pos, mul_comm]
    refine Real.exp_le_exp.mpr ?_
    have hlog_poly : Real.log (numPolygonalizations (pseudotriangleSet n) : ℝ) =
        Real.log ((n - 1 : ℕ) : ℝ) + ((n : ℝ) - 4) * Real.log 2 := by
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      rw [hpoly_eq, Real.log_mul hn1_pos.ne' (by positivity), Real.log_pow,
        Nat.cast_sub (by omega : 4 ≤ n)]; norm_num
    have hlog_surr : ((n : ℝ) - 3) * Real.log (φ + 1) - Real.log (Real.sqrt 5) ≤
        Real.log (numSurroundingPolygons (pseudotriangleSet n) : ℝ) := by
      have h1 := Real.log_le_log (div_pos (pow_pos (by linarith) _) hsqrt5_pos) hsurr_ge
      rw [Real.log_div (pow_pos (by linarith) _).ne' hsqrt5_pos.ne', Real.log_pow,
        Nat.cast_sub (by omega : 3 ≤ n)] at h1
      simpa using h1
    have hlog_n1_le : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n - 1))
        (by exact_mod_cast (by omega : n - 1 ≤ n))
    have hlog_n1_nn : 0 ≤ Real.log ((n - 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n - 1))
    have hlogn_le : Real.log (n : ℝ) ≤ δ * (n : ℝ) + Real.log (1 / δ) := by
      have hsub := Real.log_le_sub_one_of_pos (mul_pos hδ_pos (by positivity : (0 : ℝ) < n))
      rw [Real.log_mul hδ_pos.ne' (by positivity)] at hsub
      have hinv : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
      linarith
    have hα_logn : α * Real.log ((n - 1 : ℕ) : ℝ) ≤ (|α| + 2) * Real.log (n : ℝ) := by
      have h1 : α * Real.log ((n - 1 : ℕ) : ℝ) ≤ (|α| + 2) * Real.log ((n - 1 : ℕ) : ℝ) := by
        nlinarith [le_abs_self α]
      have h2 : (|α| + 2) * Real.log ((n - 1 : ℕ) : ℝ) ≤ (|α| + 2) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_n1_le (by positivity)
      exact h1.trans h2
    have hδ_mul : (|α| + 2) * (δ * (n : ℝ)) = (ε * Real.log 2 / 2) * (n : ℝ) := by
      dsimp only [δ]; field_simp [show |α| + 2 ≠ 0 by positivity]
    have hBn : B < (ε * Real.log 2 / 2) * (n : ℝ) := by
      have h1 : B / (ε * Real.log 2 / 2) < (n : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hnM)
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε * Real.log 2 / 2)).mp h1
      linarith
    have hα_def : α * Real.log 2 = Real.log (φ + 1) - ε * Real.log 2 := by
      dsimp only [α]; field_simp [hlog2_pos.ne']
    have h4α : -4 * α * Real.log 2 ≤ 4 * |α| * Real.log 2 := by
      nlinarith [neg_le_abs α]
    rw [hlog_poly]
    have hstep1 : α * (Real.log ((n - 1 : ℕ) : ℝ) + ((n : ℝ) - 4) * Real.log 2) =
        α * Real.log ((n - 1 : ℕ) : ℝ) + (n : ℝ) * (Real.log (φ + 1) - ε * Real.log 2) -
          4 * α * Real.log 2 := by
      linear_combination (n : ℝ) * hα_def
    rw [hstep1]
    have hstep2 : (|α| + 2) * Real.log (n : ℝ) ≤
        (ε * Real.log 2 / 2) * (n : ℝ) + (|α| + 2) * Real.log (1 / δ) := by
      have := mul_le_mul_of_nonneg_left hlogn_le (by positivity : (0 : ℝ) ≤ |α| + 2)
      linarith
    dsimp only [B] at hBn
    linarith [abs_nonneg α]

end Papers.arxiv_2303_00147
