module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Basiak, Marcin Bienkowski,
   Agnieszka Tatarczuk, "An Improved Deterministic Algorithm for the Online Min-Sum Set Cover
   Problem", arXiv:2306.17755, https://arxiv.org/abs/2306.17755. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17755.Phase
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness of the Analysis (Appendix A, Theorem 14) and Joint Non-Vacuity Witnesses

This module formalizes Theorem 14 (`thm:lower_bound`) from Appendix A of Basiak, Bienkowski,
and Tatarczuk (`arXiv:2306.17755`), showing that for every positive integer `c`, the competitive
ratio of `\DLM_c` in the dynamic scenario is at least `r^2 / 3` (`Ω(r^2)`). We also provide a
concrete non-degenerate joint non-vacuity witness inhabiting the model, algorithm, potential
parameters, and schedules (`headline_nonvacuity`).

## Main results

* `Papers.arxiv_2306_17755.dlmC_dynamic_lower_bound`,
  `Papers.arxiv_2306_17755.dlmC_isCompetitive_lower_bound`: Theorem 14 (`thm:lower_bound`) —
  for every `c ≥ 1` and `r ≥ 1`, any dynamic competitive ratio `ρ` attained by `\DLM_c` on
  universe size `n = r^2 + c * r` satisfies `ρ ≥ r^2 / 3`.
* `Papers.arxiv_2306_17755.headline_nonvacuity`: concrete non-degenerate intended-domain
  witness (`α = Fin 6`, `r = 2`, `c = 1`).
-/

public section

namespace Papers.arxiv_2306_17755

open Cslib.DataStructure.Online Cslib.DataStructure.ListUpdate

/-! ### List helpers -/

private theorem exists_append_singleton_of_ne_nil {α : Type*} {L : List α} (hne : L ≠ []) :
    ∃ (P : List α) (a : α), L = P ++ [a] :=
  ⟨L.dropLast, L.getLast hne, (List.dropLast_append_getLast hne).symm⟩

private theorem filter_append_filter_not_perm {α : Type*} (p : α → Bool) (L : List α) :
    (L.filter p ++ L.filter (fun x => !p x)).Perm L := by
  induction L with
  | nil => exact List.Perm.refl []
  | cons a t ih =>
    cases hp : p a with
    | true =>
      simp only [List.filter_cons, hp, Bool.not_true]
      exact ih.cons a
    | false =>
      simp only [List.filter_cons, hp, Bool.not_false]
      exact List.perm_middle.trans (ih.cons a)

/-! ### Hitting set `A*` and cyclic block structure -/

section LowerBoundTheorem

/-- Hitting set `A* ⊆ Fin (r^2 + c * r)` for `r ≥ 2`: every `(r - 1)`-th element of each of the
`r` contiguous blocks of size `c + r`. -/
private def hitSet (r c : ℕ) : Finset (Fin (r ^ 2 + c * r)) :=
  Finset.univ.filter fun x => (x.1 % (c + r)) % (r - 1) = 0

/-- Cardinality bound `|A*| ≤ 2c + 2r` for `r ≥ 2`. -/
private theorem card_hitSet_le {r c : ℕ} (hr : 2 ≤ r) :
    (hitSet r c).card ≤ 2 * c + 2 * r := by
  set k := (c + 2 * r - 2) / (r - 1)
  have hr1_pos : 0 < r - 1 := by omega
  have hk_le : k * (r - 1) ≤ c + 2 * r - 2 := Nat.div_mul_le_self _ _
  have hsub : hitSet r c ⊆
      (Finset.range r ×ˢ Finset.range k).attach.image fun p =>
        ⟨p.1.1 * (c + r) + p.1.2 * (r - 1), by
          have hp := Finset.mem_product.1 p.2
          have hi : p.1.1 < r := Finset.mem_range.1 hp.1
          have hq : p.1.2 < k := Finset.mem_range.1 hp.2
          have hqr : p.1.2 * (r - 1) < c + r := by
            have h1 : (p.1.2 + 1) * (r - 1) ≤ k * (r - 1) := Nat.mul_le_mul_right _ hq
            have h2 : (p.1.2 + 1) * (r - 1) = p.1.2 * (r - 1) + (r - 1) := by ring
            omega
          have hmul : (p.1.1 + 1) * (c + r) ≤ r * (c + r) := Nat.mul_le_mul_right _ hi
          have hmul1 : (p.1.1 + 1) * (c + r) = p.1.1 * (c + r) + (c + r) := by ring
          have hmul2 : r * (c + r) = r ^ 2 + c * r := by ring
          omega⟩ := by
    intro x hx
    have hmod : (x.1 % (c + r)) % (r - 1) = 0 := (Finset.mem_filter.1 hx).2
    set i := x.1 / (c + r)
    set t := x.1 % (c + r)
    set q := t / (r - 1)
    have hcr_pos : 0 < c + r := by omega
    have hi_lt : i < r := by
      have hxlt : x.1 < r * (c + r) := by
        have hmul2 : r * (c + r) = r ^ 2 + c * r := by ring
        have := x.2
        omega
      exact (Nat.div_lt_iff_lt_mul hcr_pos).2 hxlt
    have ht_lt : t < c + r := Nat.mod_lt x.1 hcr_pos
    have hq_lt : q < k := by
      have hdiv_eq : q * (r - 1) = t := by
        have hdm := Nat.div_add_mod t (r - 1)
        rw [hmod, Nat.add_zero, Nat.mul_comm] at hdm
        exact hdm
      have h1 : (q + 1) * (r - 1) ≤ c + 2 * r - 2 := by
        have h2 : (q + 1) * (r - 1) = q * (r - 1) + (r - 1) := by ring
        omega
      exact (Nat.le_div_iff_mul_le hr1_pos).2 h1
    have hmem_prod : (i, q) ∈ Finset.range r ×ˢ Finset.range k :=
      Finset.mem_product.2 ⟨Finset.mem_range.2 hi_lt, Finset.mem_range.2 hq_lt⟩
    refine Finset.mem_image.2 ⟨⟨(i, q), hmem_prod⟩, Finset.mem_attach _ _, ?_⟩
    ext
    have h1 : (c + r) * i + t = x.1 := Nat.div_add_mod x.1 (c + r)
    have h2 : (r - 1) * q + t % (r - 1) = t := Nat.div_add_mod t (r - 1)
    rw [hmod, Nat.add_zero] at h2
    dsimp only
    have h1' : i * (c + r) = (c + r) * i := Nat.mul_comm _ _
    have h2' : q * (r - 1) = (r - 1) * q := Nat.mul_comm _ _
    omega
  have hcard : (hitSet r c).card ≤ r * k := by
    calc
      (hitSet r c).card ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.range r ×ˢ Finset.range k).attach.card := Finset.card_image_le
      _ = (Finset.range r ×ˢ Finset.range k).card := Finset.card_attach
      _ = r * k := by simp only [Finset.card_product, Finset.card_range]
  have hmul : (r - 1) * (r * k) ≤ (r - 1) * (2 * c + 2 * r) := by
    have h1 : (r - 1) * (r * k) = r * (k * (r - 1)) := by ring
    have h2 : r * (k * (r - 1)) ≤ r * (c + 2 * r - 2) := Nat.mul_le_mul_left r hk_le
    have h3 : r * (c + 2 * r - 2) + 2 * r = r * c + 2 * r * r := by
      have : c + 2 * r - 2 + 2 = c + 2 * r := by omega
      calc
        r * (c + 2 * r - 2) + 2 * r = r * (c + 2 * r - 2 + 2) := by ring
        _ = r * (c + 2 * r) := by rw [this]
        _ = r * c + 2 * r * r := by ring
    have h4 : (r - 1) * (2 * c + 2 * r) + (2 * c + 2 * r) = r * (2 * c + 2 * r) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    have h5 : r * (2 * c + 2 * r) = 2 * (r * c) + 2 * r * r := by ring
    have h6 : 2 * c ≤ r * c := Nat.mul_le_mul_right c hr
    omega
  have hrk_le : r * k ≤ 2 * c + 2 * r := Nat.le_of_mul_le_mul_left hmul hr1_pos
  omega

/-- Original block `i < r` of size `c + r` in `List.finRange (r^2 + c * r)`. -/
private def origBlock (r c i : ℕ) : List (Fin (r ^ 2 + c * r)) :=
  ((List.finRange (r ^ 2 + c * r)).drop (i * (c + r))).take (c + r)

private theorem length_origBlock {r c i : ℕ} (hi : i < r) :
    (origBlock r c i).length = c + r := by
  simp only [origBlock, List.length_take, List.length_drop, List.length_finRange]
  have h1 : (i + 1) * (c + r) ≤ r * (c + r) := Nat.mul_le_mul_right _ hi
  have h2 : (i + 1) * (c + r) = i * (c + r) + (c + r) := by ring
  have h3 : r * (c + r) = r ^ 2 + c * r := by ring
  omega

private theorem getElem_origBlock {r c i t : ℕ} (hi : i < r) (ht : t < c + r) :
    ((origBlock r c i)[t]'(by rw [length_origBlock hi]; exact ht)).1 = i * (c + r) + t := by
  simp only [origBlock, List.getElem_take, List.getElem_drop, List.getElem_finRange, Fin.val_cast]

/-- In any cyclic rotation of `origBlock r c i`, the last `r - 1` elements contain an element of
`hitSet r c`. -/
private theorem exists_mem_hitSet_of_rotate {r c i s : ℕ} (hr : 2 ≤ r) (hi : i < r) :
    ∃ x ∈ ((origBlock r c i).rotate s).drop (c + 1), x ∈ hitSet r c := by
  set L := origBlock r c i
  have hLlen : L.length = c + r := length_origBlock hi
  have hcr_pos : 0 < c + r := by omega
  set u := (s + c + 1) % (c + r)
  have hu_lt : u < c + r := Nat.mod_lt _ hcr_pos
  have hex_j : ∃ j < r - 1, ((u + j) % (c + r)) % (r - 1) = 0 := by
    by_cases h0 : u % (r - 1) = 0
    · exact ⟨0, by omega, by simpa only [Nat.add_zero, Nat.mod_eq_of_lt hu_lt] using h0⟩
    · set d := (r - 1) - u % (r - 1)
      have hmod_pos : 0 < u % (r - 1) := Nat.pos_of_ne_zero h0
      have hmod_lt : u % (r - 1) < r - 1 := Nat.mod_lt u (by omega)
      have hd_lt : d < r - 1 := by omega
      by_cases hwrap : u + d < c + r
      · refine ⟨d, hd_lt, ?_⟩
        rw [Nat.mod_eq_of_lt hwrap]
        have hdm : (r - 1) * (u / (r - 1)) + u % (r - 1) = u := Nat.div_add_mod u (r - 1)
        have hmul : u + d = (u / (r - 1) + 1) * (r - 1) := by
          have h1 : (u / (r - 1) + 1) * (r - 1) = (r - 1) * (u / (r - 1)) + (r - 1) := by ring
          omega
        rw [hmul, Nat.mul_mod_left]
      · refine ⟨c + r - u, by omega, ?_⟩
        rw [Nat.add_sub_cancel' (Nat.le_of_lt hu_lt), Nat.mod_self, Nat.zero_mod]
  obtain ⟨j, hj_lt, hj_mod⟩ := hex_j
  have hidx_lt : c + 1 + j < (L.rotate s).length := by
    rw [List.length_rotate, hLlen]
    omega
  set x := (L.rotate s)[c + 1 + j]'hidx_lt
  have hx_mem_drop : x ∈ (L.rotate s).drop (c + 1) := by
    have hj_drop : j < ((L.rotate s).drop (c + 1)).length := by
      simp only [List.length_drop, List.length_rotate, hLlen]
      omega
    have heq : ((L.rotate s).drop (c + 1))[j]'hj_drop = x := by
      simp only [List.getElem_drop, x]
    rw [← heq]
    exact List.getElem_mem hj_drop
  refine ⟨x, hx_mem_drop, Finset.mem_filter.2 ⟨Finset.mem_univ x, ?_⟩⟩
  have hrot_get : x = L[(c + 1 + j + s) % L.length]'(Nat.mod_lt _ (by omega)) := by
    simp only [x, List.getElem_rotate]
  have hval : x.1 = i * (c + r) + (c + 1 + j + s) % (c + r) := by
    rw [hrot_get]
    simpa only [hLlen] using getElem_origBlock hi (Nat.mod_lt (c + 1 + j + s) hcr_pos)
  have hmod_eq : x.1 % (c + r) = (u + j) % (c + r) := by
    rw [hval, Nat.mul_add_mod_self_right, Nat.mod_mod]
    have h1 : c + 1 + j + s = (s + c + 1) + j := by omega
    rw [h1, Nat.add_mod]
    simp only [u, Nat.add_mod, Nat.mod_mod]
  rw [hmod_eq]
  exact hj_mod

/-- A list of `Fin (r^2 + c * r)` is *block-rotated* if it is the concatenation of `r` blocks of
size `c + r`, each a cyclic rotation of some original block `origBlock r c i`. -/
private def IsBlockRotated (r c : ℕ) (L : List (Fin (r ^ 2 + c * r))) : Prop :=
  ∃ blocks : List (Fin r × ℕ),
    blocks.length = r ∧
      L = blocks.flatMap fun p => (origBlock r c p.1.1).rotate p.2

private theorem length_flatMap_blocks {r c : ℕ} (blocks : List (Fin r × ℕ)) :
    (blocks.flatMap fun p => (origBlock r c p.1.1).rotate p.2).length =
      blocks.length * (c + r) := by
  induction blocks with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_rotate, length_origBlock p.1.2,
      ih, List.length_cons]
    ring

private theorem isBlockRotated_finRange (r c : ℕ) :
    IsBlockRotated r c (List.finRange (r ^ 2 + c * r)) := by
  refine ⟨(List.finRange r).map fun j => (j, 0), by simp, ?_⟩
  have hlen_rhs :
      (((List.finRange r).map fun j => (j, 0)).flatMap
        fun p => (origBlock r c p.1.1).rotate p.2).length = r ^ 2 + c * r := by
    rw [length_flatMap_blocks, List.length_map, List.length_finRange]
    ring
  refine List.ext_getElem (by rw [List.length_finRange, hlen_rhs]) fun idx hidx1 hidx2 => ?_
  have hflat_get : ∀ (m : ℕ) (hm : m ≤ r) (k : ℕ) (hk : k < m * (c + r)),
      ((((List.finRange r).take m).map fun j => (j, 0)).flatMap
        fun p => (origBlock r c p.1.1).rotate p.2)[k]'(by
          rw [length_flatMap_blocks, List.length_map, List.length_take, List.length_finRange,
            Nat.min_eq_left hm]
          exact hk) = ⟨k, by
            have h1 : m * (c + r) ≤ r * (c + r) := Nat.mul_le_mul_right _ hm
            have h2 : r * (c + r) = r ^ 2 + c * r := by ring
            omega⟩ := by
    intro m hm
    induction m with
    | zero => intro k hk; simp at hk
    | succ m ih =>
      intro k hk
      have htake : (List.finRange r).take (m + 1) =
          (List.finRange r).take m ++ [⟨m, by omega⟩] := by
        have hlt : m < (List.finRange r).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hlt]
        congr 2
        ext
        simp only [List.getElem_finRange, Fin.val_cast]
      have hlen_pref :
          ((((List.finRange r).take m).map fun j => (j, 0)).flatMap
            fun p => (origBlock r c p.1.1).rotate p.2).length = m * (c + r) := by
        rw [length_flatMap_blocks, List.length_map, List.length_take, List.length_finRange,
          Nat.min_eq_left (by omega)]
      simp only [htake, List.map_append, List.map_cons, List.map_nil, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.rotate_zero]
      by_cases hkm : k < m * (c + r)
      · rw [List.getElem_append_left (by omega)]
        exact ih (by omega) k hkm
      · rw [List.getElem_append_right (by omega)]
        simp only [hlen_pref]
        ext
        have hmul : (m + 1) * (c + r) = m * (c + r) + (c + r) := by ring
        have hsub_lt : k - m * (c + r) < c + r := by omega
        have hget := getElem_origBlock (r := r) (c := c) (i := m) (t := k - m * (c + r))
          (by omega) hsub_lt
        rw [hget]
        dsimp only
        omega
  have h1 := hflat_get r (le_refl r) idx (by
    rw [List.length_finRange] at hidx1
    have hmul : r * (c + r) = r ^ 2 + c * r := by ring
    omega)
  simp only [List.take_of_length_le (by simp : (List.finRange r).length ≤ r)] at h1
  ext
  rw [h1]
  simp only [List.getElem_finRange, Fin.val_cast]

private theorem isBlockRotated_step {r c : ℕ} (hr : 2 ≤ r) {L : List (Fin (r ^ 2 + c * r))}
    (hbr : IsBlockRotated r c L) :
    let n := r ^ 2 + c * r
    let E := L.take (n - c - r)
    let A := L.drop (n - c - r)
    let A₁ := A.take (c + 1)
    let B := A.drop (c + 1)
    IsBlockRotated r c (B ++ A₁ ++ E) ∧ ∃ x ∈ B, x ∈ hitSet r c := by
  intro n E A A₁ B
  rcases hbr with ⟨blocks, hblen, rfl⟩
  set G : Fin r × ℕ → List (Fin n) := fun p => (origBlock r c p.1.1).rotate p.2
  have hne : blocks ≠ [] := by
    intro h
    rw [h] at hblen
    simp at hblen
    omega
  obtain ⟨pref, last, hblocks_eq⟩ := exists_append_singleton_of_ne_nil hne
  have hpref_len_blocks : pref.length = r - 1 := by
    have := congrArg List.length hblocks_eq
    simp only [List.length_append, List.length_singleton, hblen] at this
    omega
  have hpref_len : (pref.flatMap G).length = n - c - r := by
    rw [length_flatMap_blocks, hpref_len_blocks]
    have h1 : (r - 1) * (c + r) + (c + r) = r * (c + r) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    have h2 : r * (c + r) = n := by simp only [n]; ring
    omega
  have hL_eq : blocks.flatMap G = pref.flatMap G ++ G last := by
    rw [hblocks_eq]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hE_eq : E = pref.flatMap G := by
    change List.take (n - c - r) (blocks.flatMap G) = pref.flatMap G
    rw [hL_eq, List.take_append_of_le_length (by omega), ← hpref_len, List.take_length]
  have hA_eq : A = G last := by
    change List.drop (n - c - r) (blocks.flatMap G) = G last
    rw [hL_eq, List.drop_append_of_le_length (by omega), ← hpref_len, List.drop_length,
      List.nil_append]
  have hAlen : (G last).length = c + r := by
    simp only [G, List.length_rotate]
    exact length_origBlock last.1.2
  have hBA1_eq : B ++ A₁ = G (last.1, last.2 + (c + 1)) := by
    have hrot := List.rotate_eq_drop_append_take (l := G last) (n := c + 1) (by omega)
    change A.drop (c + 1) ++ A.take (c + 1) = G (last.1, last.2 + (c + 1))
    rw [hA_eq, ← hrot]
    simp only [G, List.rotate_rotate]
  constructor
  · refine ⟨(last.1, last.2 + (c + 1)) :: pref,
      by simp only [List.length_cons, hpref_len_blocks]; omega, ?_⟩
    change B ++ A₁ ++ E = G (last.1, last.2 + (c + 1)) ++ pref.flatMap G
    rw [hBA1_eq, hE_eq]
  · rw [show B = ((origBlock r c last.1.1).rotate last.2).drop (c + 1) by simp only [B, hA_eq, G]]
    exact exists_mem_hitSet_of_rotate hr last.1.2

/-- Generate `m` consecutive adversarial phases along with one hitting element `x ∈ hitSet r c`
per phase that belongs to all `c + 1` requests of that phase. -/
private theorem exists_m_phases {r c : ℕ} (hr : 2 ≤ r) (hc : 1 ≤ c) (m : ℕ)
    (st : DLMState (Fin (r ^ 2 + c * r)))
    (hl : IsArrangement st.list) (hb0 : ∀ z, st.budget z = 0)
    (hbr : IsBlockRotated r c st.list) :
    ∃ (phases : List (List (MSSCRequest (Fin (r ^ 2 + c * r)) r) × Fin (r ^ 2 + c * r))),
      phases.length = m ∧
        (∀ p ∈ phases, p.1.length = c + 1 ∧ p.2 ∈ hitSet r c ∧ ∀ R ∈ p.1, p.2 ∈ R.items) ∧
        m * (c + r) * (r ^ 2 + c * r - r) ≤
          (dlmC (Fin (r ^ 2 + c * r)) r c).costFrom st (phases.flatMap Prod.fst) := by
  have hn_pos : 0 < r ^ 2 + c * r := by
    have : 4 ≤ r ^ 2 := by nlinarith
    omega
  set x₀ : Fin (r ^ 2 + c * r) := ⟨0, hn_pos⟩
  have hn_card : Fintype.card (Fin (r ^ 2 + c * r)) = r ^ 2 + c * r := Fintype.card_fin _
  induction m generalizing st with
  | zero =>
    refine ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, ?_⟩
    simp only [Nat.zero_mul, Nat.zero_le]
  | succ m ih =>
    have hphase := dlmC_phase_spec (α := Fin (r ^ 2 + c * r)) (by omega : 1 ≤ r) hc hn_card x₀
      hl hb0
    dsimp only at hphase
    obtain ⟨hbud1, hlist1, hcost1, hmemB1⟩ := hphase
    have hstep_br := isBlockRotated_step hr hbr
    dsimp only at hstep_br
    obtain ⟨hbr1, xStar, hxStarB, hxStarHit⟩ := hstep_br
    set reqs1 := phaseRequests r c (by omega) x₀ st
    set st1 := (dlmC (Fin (r ^ 2 + c * r)) r c).runMem st reqs1
    have hl1 : IsArrangement st1.list :=
      ((dlmC (Fin (r ^ 2 + c * r)) r c).validMem_runMem ⟨hl, fun z => by rw [hb0 z]⟩ reqs1).1
    have hbr1' : IsBlockRotated r c st1.list := by
      change IsBlockRotated r c ((dlmC (Fin (r ^ 2 + c * r)) r c).runMem st reqs1).list
      rw [hlist1]
      exact hbr1
    obtain ⟨rest, hrest_len, hrest_spec, hrest_cost⟩ := ih st1 hl1 hbud1 hbr1'
    refine ⟨(reqs1, xStar) :: rest, by simp only [List.length_cons, hrest_len], ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hpRest
      · refine ⟨length_phaseRequests _ _ _ _ _, hxStarHit,
          fun R hR => hmemB1 R hR xStar hxStarB⟩
      · exact hrest_spec p hpRest
    · simp only [List.flatMap_cons]
      rw [costFrom_append (dlmC (Fin (r ^ 2 + c * r)) r c) st reqs1 (rest.flatMap Prod.fst)]
      change (m + 1) * (c + r) * (r ^ 2 + c * r - r) ≤
        (dlmC (Fin (r ^ 2 + c * r)) r c).costFrom st reqs1 +
          (dlmC (Fin (r ^ 2 + c * r)) r c).costFrom st1 (rest.flatMap Prod.fst)
      have hmul : (m + 1) * (c + r) * (r ^ 2 + c * r - r) =
          (c + r) * (r ^ 2 + c * r - r) + m * (c + r) * (r ^ 2 + c * r - r) := by ring
      omega

/-- Offline arrangement invariant: `L` is an arrangement with all elements of `hitSet r c` in the
first `(hitSet r c).card` positions. -/
private def HitSetAtFront (r c : ℕ) (L : List (Fin (r ^ 2 + c * r))) : Prop :=
  IsArrangement L ∧ ∀ x ∈ hitSet r c, L.idxOf x < (hitSet r c).card

private theorem exists_hitSetAtFront (r c : ℕ) :
    ∃ L : List (Fin (r ^ 2 + c * r)), HitSetAtFront r c L := by
  set L₀ := List.finRange (r ^ 2 + c * r)
  set P := L₀.filter fun x => decide (x ∈ hitSet r c)
  set Q := L₀.filter fun x => !decide (x ∈ hitSet r c)
  have hperm : (P ++ Q).Perm L₀ :=
    filter_append_filter_not_perm (fun x => decide (x ∈ hitSet r c)) L₀
  have hL₀ : IsArrangement L₀ := ⟨List.nodup_finRange _, fun x => List.mem_finRange x⟩
  have hPQ : IsArrangement (P ++ Q) :=
    ⟨(List.Perm.nodup_iff hperm).2 hL₀.1, fun x => hperm.mem_iff.2 (hL₀.2 x)⟩
  have hPlen : P.length = (hitSet r c).card := by
    have hPnd : P.Nodup := hL₀.1.filter _
    have htoFin : P.toFinset = hitSet r c := by
      ext x
      simp only [P, L₀, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
    rw [← htoFin, List.toFinset_card_of_nodup hPnd]
  refine ⟨P ++ Q, hPQ, fun x hx => ?_⟩
  have hxP : x ∈ P := by
    simp only [P, L₀, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, hx]
  rw [List.idxOf_append_of_mem hxP, ← hPlen]
  exact List.idxOf_lt_length_iff.2 hxP

private theorem hitSetAtFront_moveToFront {r c : ℕ} {L : List (Fin (r ^ 2 + c * r))}
    (hL : HitSetAtFront r c L) {x : Fin (r ^ 2 + c * r)} (hx : x ∈ hitSet r c) :
    HitSetAtFront r c (moveToFront x L) ∧
      pos (moveToFront x L) x = 1 ∧
      inversions L (moveToFront x L) ≤ (hitSet r c).card - 1 := by
  refine ⟨⟨isArrangement_moveToFront hL.1 x, fun y hy => ?_⟩, pos_moveToFront_self L x, ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      rw [idxOf_moveToFront_self]
      exact Finset.card_pos.2 ⟨y, hy⟩
    · rcases lt_trichotomy (pos L y) (pos L x) with hlt | heq | hgt
      · have hpos' := pos_moveToFront_of_lt hL.1 hlt
        have hlt_x := hL.2 x hx
        simp only [pos_eq_idxOf_add_one] at hlt hpos'
        omega
      · exact absurd ((pos_inj hL.1).1 heq) hyx
      · have hpos' := pos_moveToFront_of_gt hL.1 hgt
        have hlt_y := hL.2 y hy
        simp only [pos_eq_idxOf_add_one] at hpos'
        omega
  · rw [inversions_moveToFront hL.1 x]
    have := hL.2 x hx
    omega

/-- Offline schedule serving a list of phases `(rs, x)` starting from a `HitSetAtFront`
arrangement `Loff` that already has the first phase's hitting element at position `1`. -/
private theorem exists_offline_from_front {r c : ℕ} (hr : 2 ≤ r)
    (phases : List (List (MSSCRequest (Fin (r ^ 2 + c * r)) r) × Fin (r ^ 2 + c * r)))
    (hspec : ∀ p ∈ phases, p.1.length = c + 1 ∧ p.2 ∈ hitSet r c ∧ ∀ R ∈ p.1, p.2 ∈ R.items)
    (Loff : List (Fin (r ^ 2 + c * r))) (hfront : HitSetAtFront r c Loff)
    (hfirst : ∀ p rest, phases = p :: rest → pos Loff p.2 = 1) :
    ∃ offStates : List (List (Fin (r ^ 2 + c * r))),
      (msscProblem (Fin (r ^ 2 + c * r)) r).ValidSchedule Loff (phases.flatMap Prod.fst)
          offStates ∧
        (msscProblem (Fin (r ^ 2 + c * r)) r).scheduleCost Loff (phases.flatMap Prod.fst)
            offStates ≤
          phases.length * (3 * c + 3 * r) := by
  induction phases generalizing Loff with
  | nil =>
    exact ⟨[], trivial, Nat.zero_le _⟩
  | cons p rest ih =>
    obtain ⟨hlen_p, hx_hit, hx_mem⟩ := hspec p List.mem_cons_self
    have hpos_p : pos Loff p.2 = 1 := hfirst p rest rfl
    have hcard_hit : (hitSet r c).card ≤ 2 * c + 2 * r := card_hitSet_le hr
    have hp_ne : p.1 ≠ [] := by
      intro h; rw [h] at hlen_p; simp at hlen_p
    obtain ⟨rs0, Rlast, hp_eq⟩ := exists_append_singleton_of_ne_nil hp_ne
    have hrs0_len : rs0.length = c := by
      have := congrArg List.length hp_eq
      simp only [List.length_append, List.length_singleton, hlen_p] at this
      omega
    let Lnext : List (Fin (r ^ 2 + c * r)) :=
      match rest with
      | [] => Loff
      | q :: _ => moveToFront q.2 Loff
    have hLnext_prop :
        HitSetAtFront r c Lnext ∧
          inversions Loff Lnext ≤ 2 * c + 2 * r - 1 ∧
          (∀ q rest', rest = q :: rest' → pos Lnext q.2 = 1) := by
      cases rest with
      | nil =>
        refine ⟨hfront, ?_, fun _ _ h => by cases h⟩
        simp only [Lnext, inversions_self]
        omega
      | cons q rest' =>
        have hq_hit : q.2 ∈ hitSet r c :=
          (hspec q (List.mem_cons_of_mem _ List.mem_cons_self)).2.1
        obtain ⟨hf', hp', hinv'⟩ := hitSetAtFront_moveToFront hfront hq_hit
        refine ⟨hf', ?_, fun q' _ h => ?_⟩
        · dsimp only [Lnext]
          omega
        · injection h with hq_eq _
          subst hq_eq
          exact hp'
    obtain ⟨restStates, hrest_valid, hrest_cost⟩ :=
      ih (fun q hq => hspec q (List.mem_cons_of_mem _ hq)) Lnext hLnext_prop.1 hLnext_prop.2.2
    set states0 := List.replicate c Loff
    have hsched0 : (msscProblem (Fin (r ^ 2 + c * r)) r).ValidSchedule Loff rs0 states0 ∧
        (msscProblem (Fin (r ^ 2 + c * r)) r).finalState Loff states0 = Loff ∧
        (msscProblem (Fin (r ^ 2 + c * r)) r).scheduleCost Loff rs0 states0 ≤ c := by
      have haux : ∀ (rs : List (MSSCRequest (Fin (r ^ 2 + c * r)) r)),
          (∀ R ∈ rs, p.2 ∈ R.items) →
          (msscProblem (Fin (r ^ 2 + c * r)) r).ValidSchedule Loff rs
              (List.replicate rs.length Loff) ∧
            (msscProblem (Fin (r ^ 2 + c * r)) r).finalState Loff
              (List.replicate rs.length Loff) = Loff ∧
            (msscProblem (Fin (r ^ 2 + c * r)) r).scheduleCost Loff rs
              (List.replicate rs.length Loff) ≤ rs.length := by
        intro rs hrs
        induction rs with
        | nil => exact ⟨trivial, rfl, Nat.le_refl 0⟩
        | cons R rs' ih' =>
          obtain ⟨hv', hf', hc'⟩ := ih' fun R' hR' => hrs R' (List.mem_cons_of_mem _ hR')
          have hacc : accessCostStep Loff R ≤ 1 := by
            have := accessCostStep_le_of_mem Loff R (hrs R List.mem_cons_self)
            omega
          refine ⟨⟨⟨hfront.1, hfront.1⟩, hv'⟩, hf', ?_⟩
          change msscStepCost Loff R Loff +
              (msscProblem (Fin (r ^ 2 + c * r)) r).scheduleCost Loff rs'
                (List.replicate rs'.length Loff) ≤
            rs'.length + 1
          rw [msscStepCost_self]
          omega
      have hres := haux rs0 fun R hR => hx_mem R (hp_eq ▸ List.mem_append_left _ hR)
      simpa only [hrs0_len, states0] using hres
    have hlast_step :
        (msscProblem (Fin (r ^ 2 + c * r)) r).ValidSchedule Loff [Rlast] [Lnext] ∧
        (msscProblem (Fin (r ^ 2 + c * r)) r).finalState Loff [Lnext] = Lnext ∧
        (msscProblem (Fin (r ^ 2 + c * r)) r).scheduleCost Loff [Rlast] [Lnext] ≤
          2 * c + 2 * r := by
      have hacc : accessCostStep Loff Rlast ≤ 1 := by
        have hmem := hx_mem Rlast (hp_eq ▸ List.mem_append_right _ List.mem_cons_self)
        have := accessCostStep_le_of_mem Loff Rlast hmem
        omega
      refine ⟨⟨⟨hfront.1, hLnext_prop.1.1⟩, trivial⟩, rfl, ?_⟩
      change msscStepCost Loff Rlast Lnext + 0 ≤ 2 * c + 2 * r
      rw [msscStepCost_eq]
      have := hLnext_prop.2.1
      omega
    refine ⟨(states0 ++ [Lnext]) ++ restStates, ?_, ?_⟩
    · simp only [List.flatMap_cons, hp_eq]
      have hv_p : (msscProblem (Fin (r ^ 2 + c * r)) r).ValidSchedule Loff (rs0 ++ [Rlast])
          (states0 ++ [Lnext]) := by
        refine Problem.validSchedule_append (P := msscProblem (Fin (r ^ 2 + c * r)) r) hsched0.1 ?_
        rw [hsched0.2.1]
        exact hlast_step.1
      refine Problem.validSchedule_append (P := msscProblem (Fin (r ^ 2 + c * r)) r) hv_p ?_
      rw [Problem.finalState_append, hsched0.2.1, hlast_step.2.1]
      exact hrest_valid
    · simp only [List.flatMap_cons, hp_eq, List.length_cons]
      have hlen_p_states : (states0 ++ [Lnext]).length = (rs0 ++ [Rlast]).length := by
        simp only [states0, List.length_append, List.length_replicate, List.length_singleton,
          hrs0_len]
      rw [Problem.scheduleCost_append (P := msscProblem (Fin (r ^ 2 + c * r)) r) hlen_p_states,
        Problem.finalState_append, hsched0.2.1, hlast_step.2.1]
      have hlen0 : states0.length = rs0.length := by
        simp only [states0, List.length_replicate, hrs0_len]
      rw [Problem.scheduleCost_append (P := msscProblem (Fin (r ^ 2 + c * r)) r) hlen0,
        hsched0.2.1]
      have hmul : (rest.length + 1) * (3 * c + 3 * r) =
          (3 * c + 3 * r) + rest.length * (3 * c + 3 * r) := by ring
      omega

/-- **Theorem 14 (`thm:lower_bound`)**: For every positive integer `c ≥ 1` and every `r ≥ 1`, any
dynamic competitive ratio `ρ : ℝ` (even with an arbitrary additive constant `ξ : ℝ`) attained by
`\DLM_c` on universe size `n = r^2 + c * r` satisfies `ρ ≥ r^2 / 3`. -/
theorem dlmC_dynamic_lower_bound {c r : ℕ} (hc : 1 ≤ c) (hr : 1 ≤ r) {ρ ξ : ℝ}
    (hcomp : ∀ (s₀ : List (Fin (r ^ 2 + c * r))), IsArrangement s₀ →
      ∀ reqs offStates,
        (msscProblem (Fin (r ^ 2 + c * r)) r).ValidSchedule s₀ reqs offStates →
        (((dlmC (Fin (r ^ 2 + c * r)) r c).cost s₀ reqs : ℕ) : ℝ) ≤
          ρ * (((msscProblem (Fin (r ^ 2 + c * r)) r).scheduleCost s₀ reqs offStates : ℕ) : ℝ) +
            ξ) :
    (r : ℝ) ^ 2 / 3 ≤ ρ := by
  have hn_pos : 0 < r ^ 2 + c * r := by
    have : 1 ≤ r ^ 2 := by nlinarith
    omega
  set L₀ : List (Fin (r ^ 2 + c * r)) := List.finRange (r ^ 2 + c * r)
  have hL₀ : IsArrangement L₀ := ⟨List.nodup_finRange _, fun x => List.mem_finRange x⟩
  -- Helper: any single-request repeat forces `k ≤ costFrom`.
  have hcost_rep : ∀ (R : MSSCRequest (Fin (r ^ 2 + c * r)) r) (st : DLMState (Fin (r ^ 2 + c * r)))
      (k : ℕ), k ≤ (dlmC (Fin (r ^ 2 + c * r)) r c).costFrom st (List.replicate k R) := by
    intro R st k
    induction k generalizing st with
    | zero => exact Nat.le_refl 0
    | succ k ih =>
      rw [List.replicate_succ]
      change k + 1 ≤ msscStepCost st.list R (dlmCStep c st R).list +
        (dlmC (Fin (r ^ 2 + c * r)) r c).costFrom (dlmCStep c st R) (List.replicate k R)
      have h1 := one_le_accessCostStep st.list R
      have h2 := ih (dlmCStep c st R)
      rw [msscStepCost_eq]
      omega
  by_cases hr1 : r = 1
  · -- Case `r = 1`: repeating `{0}` `m` times gives `dlmC ≥ m` and `OFF = m`, hence `ρ ≥ 1 ≥ 1/3`.
    subst hr1
    set x₀ : Fin (1 ^ 2 + c * 1) := ⟨0, hn_pos⟩
    set R0 : MSSCRequest (Fin (1 ^ 2 + c * 1)) 1 := ⟨{x₀}, Finset.singleton_nonempty x₀, by simp⟩
    have hoff_eq : ∀ m : ℕ,
        (msscProblem (Fin (1 ^ 2 + c * 1)) 1).ValidSchedule L₀ (List.replicate m R0)
            (List.replicate m L₀) ∧
          (msscProblem (Fin (1 ^ 2 + c * 1)) 1).scheduleCost L₀ (List.replicate m R0)
            (List.replicate m L₀) = m := by
      intro m
      induction m with
      | zero => exact ⟨trivial, rfl⟩
      | succ m ih =>
        refine ⟨⟨⟨hL₀, hL₀⟩, ih.1⟩, ?_⟩
        change msscStepCost L₀ R0 L₀ +
            (msscProblem (Fin (1 ^ 2 + c * 1)) 1).scheduleCost L₀ (List.replicate m R0)
              (List.replicate m L₀) = m + 1
        rw [ih.2, msscStepCost_self]
        have hpos0 : pos L₀ x₀ = 1 := by
          simp only [pos_eq_idxOf_add_one, L₀]
          have h0 := List.Nodup.idxOf_getElem (List.nodup_finRange (1 ^ 2 + c * 1)) 0
            (by simp)
          have hget : (List.finRange (1 ^ 2 + c * 1))[0]'(by simp) = x₀ := by
            ext
            simp only [List.getElem_finRange, Fin.val_cast, x₀]
          rw [hget] at h0
          rw [h0]
        have hacc : accessCostStep L₀ R0 = 1 := by
          refine le_antisymm ?_ (one_le_accessCostStep L₀ R0)
          have := accessCostStep_le_of_mem L₀ R0 (Finset.mem_singleton_self x₀)
          omega
        omega
    by_contra hlt
    push Not at hlt
    have hgap : 0 < 1 - ρ := by norm_num at hlt; linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (ξ / (1 - ρ))
    have h1 := hcomp L₀ hL₀ (List.replicate m R0) (List.replicate m L₀) (hoff_eq m).1
    rw [(hoff_eq m).2, (dlmC (Fin (1 ^ 2 + c * 1)) 1 c).cost_eq_costFrom hL₀] at h1
    have h2 : (m : ℝ) ≤
        (((dlmC (Fin (1 ^ 2 + c * 1)) 1 c).costFrom (DLMState.init L₀)
          (List.replicate m R0) : ℕ) : ℝ) := by
      exact_mod_cast hcost_rep R0 (DLMState.init L₀) m
    have h3 : ξ < (m : ℝ) * (1 - ρ) := (div_lt_iff₀ hgap).1 hm
    linarith
  · -- Main case `r ≥ 2`: `m` phases with initial setup to `HitSetAtFront`.
    have hr2 : 2 ≤ r := by omega
    obtain ⟨Lfront, hfront⟩ := exists_hitSetAtFront r c
    have hρ_nn : 0 ≤ ρ := by
      by_contra hneg
      push Not at hneg
      set x0 : Fin (r ^ 2 + c * r) := ⟨0, hn_pos⟩
      set R1 : MSSCRequest (Fin (r ^ 2 + c * r)) r :=
        ⟨{x0}, Finset.singleton_nonempty x0, by simp; omega⟩
      obtain ⟨k, hk⟩ := exists_nat_gt ξ
      have hvalid_all : ∀ k' : ℕ,
          (msscProblem (Fin (r ^ 2 + c * r)) r).ValidSchedule L₀ (List.replicate k' R1)
            (List.replicate k' L₀) := by
        intro k'
        induction k' with
        | zero => trivial
        | succ k' ih' => exact ⟨⟨hL₀, hL₀⟩, ih'⟩
      have hvalid1 := hvalid_all k
      have hcomp1 := hcomp L₀ hL₀ (List.replicate k R1) (List.replicate k L₀) hvalid1
      rw [(dlmC (Fin (r ^ 2 + c * r)) r c).cost_eq_costFrom hL₀] at hcomp1
      have hcost1R : (k : ℝ) ≤
          (((dlmC (Fin (r ^ 2 + c * r)) r c).costFrom (DLMState.init L₀)
            (List.replicate k R1) : ℕ) : ℝ) := by
        exact_mod_cast hcost_rep R1 (DLMState.init L₀) k
      have hoff_nn : (0 : ℝ) ≤
          (((msscProblem (Fin (r ^ 2 + c * r)) r).scheduleCost L₀ (List.replicate k R1)
            (List.replicate k L₀) : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hbound_m : ∀ m : ℕ, 1 ≤ m →
        ((m * (c + r) * (r ^ 2 + c * r - r) : ℕ) : ℝ) ≤
          ρ * (((r ^ 2 + c * r) + (r ^ 2 + c * r) * (r ^ 2 + c * r) +
            m * (3 * c + 3 * r) : ℕ) : ℝ) + ξ := by
      intro m hm1
      obtain ⟨phases, hplen, hpspec, hpcost⟩ :=
        exists_m_phases hr2 hc m (DLMState.init L₀) hL₀ (fun _ => rfl) (isBlockRotated_finRange r c)
      cases hph : phases with
      | nil => rw [hph] at hplen; simp at hplen; omega
      | cons p0 rest =>
        have hp0_spec := hpspec p0 (hph ▸ List.mem_cons_self)
        have hrest_spec : ∀ q ∈ rest, q.1.length = c + 1 ∧ q.2 ∈ hitSet r c ∧
            ∀ R ∈ q.1, q.2 ∈ R.items :=
          fun q hq => hpspec q (hph ▸ List.mem_cons_of_mem _ hq)
        cases hp0_reqs : p0.1 with
        | nil => rw [hp0_reqs] at hp0_spec; simp at hp0_spec
        | cons R0 rs0 =>
          have hrs0_len : rs0.length = c := by
            have := hp0_spec.1; rw [hp0_reqs] at this; simp at this; omega
          obtain ⟨hfront0, hpos0, _⟩ := hitSetAtFront_moveToFront hfront hp0_spec.2.1
          set L0' := moveToFront p0.2 Lfront
          let L1 : List (Fin (r ^ 2 + c * r)) :=
            match rest with
            | [] => L0'
            | q :: _ => moveToFront q.2 L0'
          have hL1_prop :
              HitSetAtFront r c L1 ∧
                inversions L0' L1 ≤ 2 * c + 2 * r - 1 ∧
                (∀ q rest', rest = q :: rest' → pos L1 q.2 = 1) := by
            have hcard_hit : (hitSet r c).card ≤ 2 * c + 2 * r := card_hitSet_le hr2
            cases rest with
            | nil =>
              refine ⟨hfront0, ?_, fun _ _ h => by cases h⟩
              simp only [L1, inversions_self]
              omega
            | cons q rest' =>
              have hq_hit := (hrest_spec q List.mem_cons_self).2.1
              obtain ⟨hf', hp', hinv'⟩ := hitSetAtFront_moveToFront hfront0 hq_hit
              refine ⟨hf', ?_, fun q' _ h => ?_⟩
              · dsimp only [L1]
                omega
              · injection h with hq_eq _
                subst hq_eq
                exact hp'
          obtain ⟨restStates, hrest_valid, hrest_cost⟩ :=
            exists_offline_from_front hr2 rest hrest_spec L1 hL1_prop.1 hL1_prop.2.2
          have hrs0_ne : rs0 ≠ [] := by
            intro h; rw [h] at hrs0_len; simp at hrs0_len; omega
          obtain ⟨rsMid, Rlast0, hrs0_eq⟩ := exists_append_singleton_of_ne_nil hrs0_ne
          have hrsMid_len : rsMid.length = c - 1 := by
            have := congrArg List.length hrs0_eq
            simp only [List.length_append, List.length_singleton, hrs0_len] at this
            omega
          have hmid_sched :
              (msscProblem (Fin (r ^ 2 + c * r)) r).ValidSchedule L0' rsMid
                  (List.replicate (c - 1) L0') ∧
                (msscProblem (Fin (r ^ 2 + c * r)) r).finalState L0'
                  (List.replicate (c - 1) L0') = L0' ∧
                (msscProblem (Fin (r ^ 2 + c * r)) r).scheduleCost L0' rsMid
                  (List.replicate (c - 1) L0') ≤ c - 1 := by
            have haux : ∀ (rs : List (MSSCRequest (Fin (r ^ 2 + c * r)) r)),
                (∀ R ∈ rs, p0.2 ∈ R.items) →
                (msscProblem (Fin (r ^ 2 + c * r)) r).ValidSchedule L0' rs
                    (List.replicate rs.length L0') ∧
                  (msscProblem (Fin (r ^ 2 + c * r)) r).finalState L0'
                    (List.replicate rs.length L0') = L0' ∧
                  (msscProblem (Fin (r ^ 2 + c * r)) r).scheduleCost L0' rs
                    (List.replicate rs.length L0') ≤ rs.length := by
              intro rs hrs
              induction rs with
              | nil => exact ⟨trivial, rfl, Nat.le_refl 0⟩
              | cons R rs' ih' =>
                obtain ⟨hv', hf', hc'⟩ := ih' fun R' hR' => hrs R' (List.mem_cons_of_mem _ hR')
                have hacc : accessCostStep L0' R ≤ 1 := by
                  have := accessCostStep_le_of_mem L0' R (hrs R List.mem_cons_self)
                  omega
                refine ⟨⟨⟨hfront0.1, hfront0.1⟩, hv'⟩, hf', ?_⟩
                change msscStepCost L0' R L0' +
                    (msscProblem (Fin (r ^ 2 + c * r)) r).scheduleCost L0' rs'
                      (List.replicate rs'.length L0') ≤ rs'.length + 1
                rw [msscStepCost_self]
                omega
            have hres := haux rsMid fun R hR =>
              hp0_spec.2.2 R
                (hp0_reqs ▸ List.mem_cons_of_mem _ (hrs0_eq ▸ List.mem_append_left _ hR))
            simpa only [hrsMid_len] using hres
          have hlast0 :
              (msscProblem (Fin (r ^ 2 + c * r)) r).ValidSchedule L0' [Rlast0] [L1] ∧
                (msscProblem (Fin (r ^ 2 + c * r)) r).finalState L0' [L1] = L1 ∧
                (msscProblem (Fin (r ^ 2 + c * r)) r).scheduleCost L0' [Rlast0] [L1] ≤
                  2 * c + 2 * r := by
            have hacc : accessCostStep L0' Rlast0 ≤ 1 := by
              have hmem := hp0_spec.2.2 Rlast0
                (hp0_reqs ▸ List.mem_cons_of_mem _
                  (hrs0_eq ▸ List.mem_append_right _ List.mem_cons_self))
              have := accessCostStep_le_of_mem L0' Rlast0 hmem
              omega
            refine ⟨⟨⟨hfront0.1, hL1_prop.1.1⟩, trivial⟩, rfl, ?_⟩
            change msscStepCost L0' Rlast0 L1 + 0 ≤ 2 * c + 2 * r
            rw [msscStepCost_eq]
            have := hL1_prop.2.1
            omega
          set states0 : List (List (Fin (r ^ 2 + c * r))) :=
            L0' :: (List.replicate (c - 1) L0' ++ [L1])
          set offStates : List (List (Fin (r ^ 2 + c * r))) := states0 ++ restStates
          have hvalid_all :
              (msscProblem (Fin (r ^ 2 + c * r)) r).ValidSchedule L₀ (phases.flatMap Prod.fst)
                offStates := by
            rw [hph, List.flatMap_cons, hp0_reqs, hrs0_eq]
            change (msscProblem (Fin (r ^ 2 + c * r)) r).ValidSchedule L₀
              (R0 :: ((rsMid ++ [Rlast0]) ++ rest.flatMap Prod.fst))
              (L0' :: ((List.replicate (c - 1) L0' ++ [L1]) ++ restStates))
            refine ⟨⟨hL₀, hfront0.1⟩, ?_⟩
            have hv0 : (msscProblem (Fin (r ^ 2 + c * r)) r).ValidSchedule L0' (rsMid ++ [Rlast0])
                (List.replicate (c - 1) L0' ++ [L1]) := by
              refine Problem.validSchedule_append
                (P := msscProblem (Fin (r ^ 2 + c * r)) r) hmid_sched.1 ?_
              rw [hmid_sched.2.1]
              exact hlast0.1
            refine Problem.validSchedule_append (P := msscProblem (Fin (r ^ 2 + c * r)) r) hv0 ?_
            rw [Problem.finalState_append, hmid_sched.2.1, hlast0.2.1]
            exact hrest_valid
          have hoff_cost_le :
              (msscProblem (Fin (r ^ 2 + c * r)) r).scheduleCost L₀ (phases.flatMap Prod.fst)
                  offStates ≤
                (r ^ 2 + c * r) + (r ^ 2 + c * r) * (r ^ 2 + c * r) + m * (3 * c + 3 * r) := by
            rw [hph, List.flatMap_cons, hp0_reqs, hrs0_eq]
            change msscStepCost L₀ R0 L0' +
                (msscProblem (Fin (r ^ 2 + c * r)) r).scheduleCost L0'
                  ((rsMid ++ [Rlast0]) ++ rest.flatMap Prod.fst)
                  ((List.replicate (c - 1) L0' ++ [L1]) ++ restStates) ≤
              (r ^ 2 + c * r) + (r ^ 2 + c * r) * (r ^ 2 + c * r) + m * (3 * c + 3 * r)
            have hlen_a : (List.replicate (c - 1) L0' ++ [L1]).length =
                (rsMid ++ [Rlast0]).length := by
              simp only [List.length_append, List.length_replicate, List.length_singleton,
                hrsMid_len]
            rw [Problem.scheduleCost_append (P := msscProblem (Fin (r ^ 2 + c * r)) r) hlen_a,
              Problem.finalState_append, hmid_sched.2.1, hlast0.2.1]
            have hlen_b : (List.replicate (c - 1) L0').length = rsMid.length := by
              simp only [List.length_replicate, hrsMid_len]
            rw [Problem.scheduleCost_append (P := msscProblem (Fin (r ^ 2 + c * r)) r) hlen_b,
              hmid_sched.2.1]
            have hacc0 : accessCostStep L₀ R0 ≤ r ^ 2 + c * r := by
              have := accessCostStep_le_card hL₀ R0
              rwa [Fintype.card_fin] at this
            have hinv0 : inversions L₀ L0' ≤ (r ^ 2 + c * r) * (r ^ 2 + c * r) := by
              have h2 := two_mul_inversions_le L₀ L0'
              rw [Fintype.card_fin] at h2
              have : (r ^ 2 + c * r) * (r ^ 2 + c * r - 1) ≤
                  (r ^ 2 + c * r) * (r ^ 2 + c * r) :=
                Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
              omega
            have hrest_len : rest.length = m - 1 := by
              rw [hph] at hplen; simp at hplen; omega
            have hmul_m : m * (3 * c + 3 * r) =
                (3 * c + 3 * r) + (m - 1) * (3 * c + 3 * r) := by
              have : m = (m - 1) + 1 := by omega
              conv_lhs => rw [this]
              ring
            rw [msscStepCost_eq]
            rw [hrest_len] at hrest_cost
            omega
          have hmain := hcomp L₀ hL₀ (phases.flatMap Prod.fst) offStates hvalid_all
          rw [(dlmC (Fin (r ^ 2 + c * r)) r c).cost_eq_costFrom hL₀] at hmain
          have hdlmR : ((m * (c + r) * (r ^ 2 + c * r - r) : ℕ) : ℝ) ≤
              (((dlmC (Fin (r ^ 2 + c * r)) r c).costFrom (DLMState.init L₀)
                (phases.flatMap Prod.fst) : ℕ) : ℝ) := by
            exact_mod_cast hpcost
          have hoffR :
              (((msscProblem (Fin (r ^ 2 + c * r)) r).scheduleCost L₀ (phases.flatMap Prod.fst)
                offStates : ℕ) : ℝ) ≤
                (((r ^ 2 + c * r) + (r ^ 2 + c * r) * (r ^ 2 + c * r) +
                  m * (3 * c + 3 * r) : ℕ) : ℝ) := by
            exact_mod_cast hoff_cost_le
          nlinarith
    -- Let `m → ∞` to deduce `r^2 / 3 ≤ (n - r) / 3 ≤ ρ`.
    by_contra hlt
    push Not at hlt
    have hnr_ge : (r : ℝ) ^ 2 ≤ ((r ^ 2 + c * r - r : ℕ) : ℝ) := by
      have hnat : r ^ 2 ≤ r ^ 2 + c * r - r := by
        have : r ≤ c * r := Nat.le_mul_of_pos_left r hc
        omega
      exact_mod_cast hnat
    have hcr_pos : (0 : ℝ) < ((c + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < c + r)
    have hslope : 0 < ((c + r : ℕ) : ℝ) * (((r ^ 2 + c * r - r : ℕ) : ℝ) - 3 * ρ) := by
      have : 0 < ((r ^ 2 + c * r - r : ℕ) : ℝ) - 3 * ρ := by linarith
      exact mul_pos hcr_pos this
    set C0 : ℝ := ρ * (((r ^ 2 + c * r) + (r ^ 2 + c * r) * (r ^ 2 + c * r) : ℕ) : ℝ) + ξ
    obtain ⟨m0, hm0⟩ :=
      exists_nat_gt (C0 / (((c + r : ℕ) : ℝ) * (((r ^ 2 + c * r - r : ℕ) : ℝ) - 3 * ρ)))
    set m := max 1 m0
    have hm_ge1 : 1 ≤ m := le_max_left 1 m0
    have hm_gt :
        C0 / (((c + r : ℕ) : ℝ) * (((r ^ 2 + c * r - r : ℕ) : ℝ) - 3 * ρ)) < (m : ℝ) :=
      lt_of_lt_of_le hm0 (by exact_mod_cast le_max_right 1 m0)
    have hcontra_lt :
        C0 < (m : ℝ) * (((c + r : ℕ) : ℝ) * (((r ^ 2 + c * r - r : ℕ) : ℝ) - 3 * ρ)) :=
      (div_lt_iff₀ hslope).1 hm_gt
    have hbm := hbound_m m hm_ge1
    have h3 : (((3 * c + 3 * r : ℕ) : ℝ)) = 3 * ((c + r : ℕ) : ℝ) := by push_cast; ring
    have hL : ((m * (c + r) * (r ^ 2 + c * r - r) : ℕ) : ℝ) =
        (m : ℝ) * ((c + r : ℕ) : ℝ) * ((r ^ 2 + c * r - r : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
    have hR : ρ * (((r ^ 2 + c * r) + (r ^ 2 + c * r) * (r ^ 2 + c * r) +
          m * (3 * c + 3 * r) : ℕ) : ℝ) + ξ =
        C0 + ρ * ((m : ℝ) * (3 * ((c + r : ℕ) : ℝ))) := by
      simp only [C0]
      rw [Nat.cast_add, Nat.cast_mul, h3]
      ring
    rw [hL, hR] at hbm
    nlinarith

/-- **Theorem 14 (`thm:lower_bound`, `DetStrategy.IsCompetitive` form)**: For every `c ≥ 1` and
`r ≥ 1`, if `dlmC (Fin (r^2 + c * r)) r c` is `(ρ, ξ)`-competitive in the dynamic scenario, then
`(r : ℝ)^2 / 3 ≤ ρ`. -/
theorem dlmC_isCompetitive_lower_bound {c r ρ ξ : ℕ} (hc : 1 ≤ c) (hr : 1 ≤ r)
    (hcomp : (dlmC (Fin (r ^ 2 + c * r)) r c).IsCompetitive ρ ξ) :
    (r : ℝ) ^ 2 / 3 ≤ (ρ : ℝ) := by
  refine dlmC_dynamic_lower_bound hc hr (ρ := (ρ : ℝ)) (ξ := (ξ : ℝ)) ?_
  intro s₀ hs₀ reqs offStates hv
  have h := hcomp s₀ hs₀ reqs offStates hv
  exact_mod_cast h

end LowerBoundTheorem

/-! ### Joint non-vacuity witness on a non-degenerate intended-domain instance -/

/-- Joint non-vacuity witness inhabiting the online MSSC model, `MSSCRequest`, `IsArrangement`,
`BudgetLtPos`, `PotentialParams`, `IsMTFBasedSchedule`, `dlm`, and `dlmC` on a concrete
non-degenerate instance (`α = Fin 6`, `r = 2`, `c = 1`, `n = r^2 + c * r = 6`) with strictly
positive online and offline costs. -/
theorem headline_nonvacuity :
    ∃ (L₀ : List (Fin 6)) (reqs : List (MSSCRequest (Fin 6) 2))
      (mtfStates : List (List (Fin 6))) (P : PotentialParams 2),
      IsArrangement L₀ ∧
        2 ≤ P.α ∧
        BudgetLtPos (DLMState.init L₀) ∧
        IsMTFBasedSchedule L₀ reqs mtfStates ∧
        (msscProblem (Fin 6) 2).ValidSchedule L₀ reqs mtfStates ∧
        0 < (dlm (Fin 6) 2).cost L₀ reqs ∧
        0 < (dlmC (Fin 6) 2 1).cost L₀ reqs ∧
        0 < staticCost L₀ reqs ∧
        0 < (msscProblem (Fin 6) 2).scheduleCost L₀ reqs mtfStates := by
  set L₀ : List (Fin 6) := List.finRange 6
  have hL₀ : IsArrangement L₀ := ⟨List.nodup_finRange 6, fun x => List.mem_finRange x⟩
  set R₁ : MSSCRequest (Fin 6) 2 := ⟨{4, 5}, by simp, by decide⟩
  set R₂ : MSSCRequest (Fin 6) 2 := ⟨{3, 5}, by simp, by decide⟩
  set reqs : List (MSSCRequest (Fin 6) 2) := [R₁, R₂]
  set s₁ : List (Fin 6) := moveToFront (4 : Fin 6) L₀
  set s₂ : List (Fin 6) := moveToFront (5 : Fin 6) s₁
  set mtfStates : List (List (Fin 6)) := [s₁, s₂]
  have hmtf : IsMTFBasedSchedule L₀ reqs mtfStates :=
    ⟨⟨4, by simp [R₁], rfl⟩, ⟨⟨5, by simp [R₂], rfl⟩, trivial⟩⟩
  have hv : (msscProblem (Fin 6) 2).ValidSchedule L₀ reqs mtfStates := hmtf.validSchedule hL₀
  refine ⟨L₀, reqs, mtfStates, canonicalParams 2, hL₀, (canonicalParams 2).hα,
    budgetLtPos_init L₀, hmtf, hv, ?_, ?_, ?_, ?_⟩
  · rw [(dlm (Fin 6) 2).cost_eq_costFrom hL₀]
    change 0 < msscStepCost L₀ R₁ _ + _
    have := one_le_accessCostStep L₀ R₁
    rw [msscStepCost_eq]
    omega
  · rw [(dlmC (Fin 6) 2 1).cost_eq_costFrom hL₀]
    change 0 < msscStepCost L₀ R₁ _ + _
    have := one_le_accessCostStep L₀ R₁
    rw [msscStepCost_eq]
    omega
  · simp only [reqs, staticCost_cons, staticCost_nil, Nat.add_zero]
    have := one_le_accessCostStep L₀ R₁
    omega
  · change 0 < msscStepCost L₀ R₁ s₁ + _
    have := one_le_accessCostStep L₀ R₁
    rw [msscStepCost_eq]
    omega

end Papers.arxiv_2306_17755
