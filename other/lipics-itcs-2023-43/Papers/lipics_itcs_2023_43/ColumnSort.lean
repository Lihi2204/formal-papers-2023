module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Dobrokhotova-Maikova, Alexander
   Kozachinskiy, and Vladimir Podolskii, "Constant-Depth Sorting Networks", lipics-itcs-2023-43,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.43. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_43.DepthThree
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Depth-4 ColumnSort Upper Bound and Comparator Joining

This module formalizes two key ingredients for Section 4 of "Constant-Depth Sorting Networks"
(Dobrokhotova-Maikova, Kozachinskiy, and Podolskii; LIPIcs ITCS 2023):

1. **ColumnSort upper bound at depth 4**: A self-contained 4-layer sorting network construction on
   `r * s` wires with arity `r`, yielding for every `n` a depth-4 sorting network on `n` wires of
   arity at most `8 * n ^ (2 / 3)` (`exists_sorts_depth_four`).
2. **Comparator joining**: Joining small comparators in the first layer while preserving
   sorting correctness and all subsequent layers (`joinFirstLayer`), yielding layer-0 comparators
   of size in `[t, 3 * t]`.
-/

public section

namespace Papers.lipics_itcs_2023_43

section WireOps

/-- Transport a sorting network across an equality of wire counts. -/
@[expose] def castWires {n₁ n₂ d : ℕ} (h : n₁ = n₂) (N : SortingNetwork n₁ d) :
    SortingNetwork n₂ d :=
  h ▸ N

theorem castWires_sorts {n₁ n₂ d : ℕ} (h : n₁ = n₂) {N : SortingNetwork n₁ d}
    (hN : N.Sorts) : (castWires h N).Sorts := by
  subst h
  exact hN

theorem castWires_arity {n₁ n₂ d : ℕ} (h : n₁ = n₂) (N : SortingNetwork n₁ d) :
    (castWires h N).arity = N.arity := by
  subst h
  rfl

/-- Restrict an `(n + k)`-wire sorting network to `n` wires by fixing the last `k` wires to
`true`. -/
@[expose] def restrictWires {n d : ℕ} : (k : ℕ) → SortingNetwork (n + k) d → SortingNetwork n d
  | 0, N => N
  | k + 1, N => restrictWires k (SortingNetwork.restrictLastWire (n := n + k) N)

theorem restrictWires_sorts {n d : ℕ} :
    ∀ (k : ℕ) {N : SortingNetwork (n + k) d}, N.Sorts → (restrictWires k N).Sorts
  | 0, _, hN => hN
  | k + 1, N, hN =>
    restrictWires_sorts k (SortingNetwork.sorts_restrictLastWire (n := n + k) (N := N) hN)

theorem restrictWires_arity_le {n d : ℕ} :
    ∀ (k : ℕ) (N : SortingNetwork (n + k) d), (restrictWires k N).arity ≤ N.arity
  | 0, _ => le_rfl
  | k + 1, N =>
    (restrictWires_arity_le k _).trans (SortingNetwork.arity_restrictLastWire_le (n := n + k) N)

end WireOps

section ColumnSort4

/-- Leighton's 4-phase ColumnSort network on `r * s` wires (`1 ≤ s`, `s ∣ r`, `2 * s ^ 2 ≤ r`),
represented directly as four comparator layers via `layerOfFun`:
* layer 0: sort each column `j / r`;
* layer 1: sort each transposed congruence class `(j % r) % s`;
* layer 2: sort each column `j / r`;
* layer 3: sort each half-shifted block `(j + r / 2) / r`. -/
@[expose] def columnSort4 (r s : ℕ) : SortingNetwork (r * s) 4 where
  layers a :=
    match a with
    | ⟨0, _⟩ => layerOfFun fun j : Fin (r * s) => j.val / r
    | ⟨1, _⟩ => layerOfFun fun j : Fin (r * s) => (j.val % r) % s
    | ⟨2, _⟩ => layerOfFun fun j : Fin (r * s) => j.val / r
    | ⟨3, _⟩ => layerOfFun fun j : Fin (r * s) => (j.val + r / 2) / r

theorem arity_columnSort4_le {r s : ℕ} (hsr : s ∣ r) (hr0 : 0 < r) :
    (columnSort4 r s).arity ≤ r := by
  rw [SortingNetwork.arity_le_iff]
  intro a
  fin_cases a
  · rw [← layerArity_le_iff]
    change layerArity (layerOfFun fun j : Fin (r * s) => j.val / r) ≤ r
    refine layerArity_layerOfFun_le _ fun i => ?_
    have hcard : (Finset.univ.filter fun j : Fin (r * s) => j.val / r = i.val / r).card ≤
        (Finset.range r).card := by
      refine Finset.card_le_card_of_injOn (fun j => j.val % r)
        (fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hr0)) ?_
      intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      rw [Finset.coe_filter] at hj₁ hj₂
      exact Fin.ext (by
        have h1 := Nat.div_add_mod j₁.val r
        have h2 := Nat.div_add_mod j₂.val r
        rw [← h1, ← h2, hj₁.2, hj₂.2, heq])
    exact hcard.trans (Finset.card_range r).le
  · obtain ⟨q, hq⟩ := hsr
    have hcard_sq : s * q = r := by rw [hq, mul_comm]
    rw [← layerArity_le_iff]
    change layerArity (layerOfFun fun j : Fin (r * s) => (j.val % r) % s) ≤ r
    refine layerArity_layerOfFun_le _ fun i => ?_
    have hcard : (Finset.univ.filter fun j : Fin (r * s) =>
          (j.val % r) % s = (i.val % r) % s).card ≤
        (Finset.range (s * q)).card := by
      refine Finset.card_le_card_of_injOn (fun j => (j.val / r) * q + (j.val % r) / s) ?_ ?_
      · intro j _
        rw [Finset.mem_coe, Finset.mem_range]
        have hjc : j.val / r < s := Nat.div_lt_of_lt_mul j.isLt
        have hjq : (j.val % r) / s < q :=
          Nat.div_lt_of_lt_mul (hq ▸ Nat.mod_lt j.val hr0)
        nlinarith
      · intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        rw [Finset.coe_filter] at hj₁ hj₂
        have hj₁q : (j₁.val % r) / s < q :=
          Nat.div_lt_of_lt_mul (hq ▸ Nat.mod_lt j₁.val hr0)
        have hj₂q : (j₂.val % r) / s < q :=
          Nat.div_lt_of_lt_mul (hq ▸ Nat.mod_lt j₂.val hr0)
        have hdiv : j₁.val / r = j₂.val / r := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hm := Nat.mul_le_mul_right q (show j₁.val / r + 1 ≤ j₂.val / r by omega)
            rw [Nat.succ_mul] at hm
            exact absurd heq (ne_of_lt (lt_of_lt_of_le (Nat.add_lt_add_left hj₁q _)
              (le_trans hm (Nat.le_add_right _ _))))
          · have hm := Nat.mul_le_mul_right q (show j₂.val / r + 1 ≤ j₁.val / r by omega)
            rw [Nat.succ_mul] at hm
            exact absurd heq.symm (ne_of_lt (lt_of_lt_of_le (Nat.add_lt_add_left hj₂q _)
              (le_trans hm (Nat.le_add_right _ _))))
        have hquo : (j₁.val % r) / s = (j₂.val % r) / s := by rw [hdiv] at heq; omega
        have hrem : (j₁.val % r) % s = (j₂.val % r) % s := hj₁.2.trans hj₂.2.symm
        have hm1 := Nat.div_add_mod (j₁.val % r) s
        have hm2 := Nat.div_add_mod (j₂.val % r) s
        have hmod_eq : j₁.val % r = j₂.val % r := by rw [← hm1, ← hm2, hquo, hrem]
        have hn1 := Nat.div_add_mod j₁.val r
        have hn2 := Nat.div_add_mod j₂.val r
        exact Fin.ext (by rw [← hn1, ← hn2, hdiv, hmod_eq])
    exact hcard.trans (by rw [Finset.card_range, hcard_sq])
  · rw [← layerArity_le_iff]
    change layerArity (layerOfFun fun j : Fin (r * s) => j.val / r) ≤ r
    refine layerArity_layerOfFun_le _ fun i => ?_
    have hcard : (Finset.univ.filter fun j : Fin (r * s) => j.val / r = i.val / r).card ≤
        (Finset.range r).card := by
      refine Finset.card_le_card_of_injOn (fun j => j.val % r)
        (fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hr0)) ?_
      intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      rw [Finset.coe_filter] at hj₁ hj₂
      exact Fin.ext (by
        have h1 := Nat.div_add_mod j₁.val r
        have h2 := Nat.div_add_mod j₂.val r
        rw [← h1, ← h2, hj₁.2, hj₂.2, heq])
    exact hcard.trans (Finset.card_range r).le
  · rw [← layerArity_le_iff]
    change layerArity (layerOfFun fun j : Fin (r * s) => (j.val + r / 2) / r) ≤ r
    refine layerArity_layerOfFun_le _ fun i => ?_
    have hcard : (Finset.univ.filter fun j : Fin (r * s) =>
          (j.val + r / 2) / r = (i.val + r / 2) / r).card ≤
        (Finset.range r).card := by
      refine Finset.card_le_card_of_injOn (fun j => (j.val + r / 2) % r)
        (fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hr0)) ?_
      intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      rw [Finset.coe_filter] at hj₁ hj₂
      have h1 := Nat.div_add_mod (j₁.val + r / 2) r
      have h2 := Nat.div_add_mod (j₂.val + r / 2) r
      rw [hj₁.2] at h1
      rw [hj₂.2, ← heq] at h2
      exact Fin.ext (by omega)
    exact hcard.trans (Finset.card_range r).le

private lemma rank_div_part {r s : ℕ} (hr0 : 0 < r) (j : Fin (r * s)) :
    (Finset.univ.filter fun x : Fin (r * s) => x.val / r = j.val / r ∧ x < j).card =
      j.val % r := by
  have hrlt : j.val % r < r := Nat.mod_lt _ hr0
  have hc : j.val / r < s := Nat.div_lt_of_lt_mul j.isLt
  refine (Finset.card_bij
    (s := Finset.univ.filter fun x : Fin (r * s) => x.val / r = j.val / r ∧ x < j)
    (t := Finset.range (j.val % r))
    (fun x _ => x.val % r)
    (fun x hx => by
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_range]
      have h1 := Nat.div_add_mod x.val r
      have h2 := Nat.div_add_mod j.val r
      have hltv : x.val < j.val := hx.2.2
      rw [hx.2.1] at h1
      omega)
    (fun x₁ hx₁ x₂ hx₂ heq => by
      rw [Finset.mem_filter] at hx₁ hx₂
      have h1 := Nat.div_add_mod x₁.val r
      have h2 := Nat.div_add_mod x₂.val r
      exact Fin.ext (by rw [← h1, ← h2, hx₁.2.1, hx₂.2.1, heq]))
    (fun u hu => by
      rw [Finset.mem_range] at hu
      have hur : u < r := hu.trans hrlt
      let x : Fin (r * s) := ⟨(j.val / r) * r + u, by
        have hm := Nat.mul_le_mul_right r (show j.val / r + 1 ≤ s by omega)
        rw [Nat.succ_mul, Nat.mul_comm s r] at hm
        omega⟩
      have hxdiv : x.val / r = j.val / r := by
        dsimp [x]
        rw [add_comm, Nat.add_mul_div_right _ _ hr0, Nat.div_eq_of_lt hur, zero_add]
      have hxmod : x.val % r = u := by
        dsimp [x]
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hur]
      have h2 := Nat.div_add_mod j.val r
      rw [Nat.mul_comm r (j.val / r)] at h2
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxdiv,
        Fin.mk_lt_mk.mpr (by omega)⟩,
        hxmod⟩)).trans (Finset.card_range _)

private lemma rank_transposed_part {r s q : ℕ} (hs : 0 < s) (hq : r = q * s)
    (j : Fin (r * s)) :
    (Finset.univ.filter fun x : Fin (r * s) =>
        (x.val % r) % s = (j.val % r) % s ∧ x < j).card =
      (j.val / r) * q + (j.val % r) / s := by
  have hr0 : 0 < r := by
    by_contra hnot
    have hr0' : r = 0 := by omega
    rw [hr0', zero_mul] at j
    exact Fin.elim0 j
  have hq0 : 0 < q := by
    by_contra hnot
    have hq0' : q = 0 := by omega
    rw [hq0', zero_mul] at hq
    omega
  let p := (j.val % r) % s
  have hp : p < s := Nat.mod_lt _ hs
  let idx : Fin (r * s) → ℕ := fun x => (x.val / r) * q + (x.val % r) / s
  have hlt_eq : ∀ {x y : Fin (r * s)},
      (x.val % r) % s = (y.val % r) % s → (x < y ↔ idx x < idx y) := by
    intro x y hxy
    have hxq : (x.val % r) / s < q :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (hq ▸ Nat.mod_lt x.val hr0) (mul_comm q s))
    have hyq : (y.val % r) / s < q :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (hq ▸ Nat.mod_lt y.val hr0) (mul_comm q s))
    have hx_de : x.val = (x.val / r) * r + x.val % r := by
      rw [Nat.mul_comm (x.val / r) r]; exact (Nat.div_add_mod x.val r).symm
    have hy_de : y.val = (y.val / r) * r + y.val % r := by
      rw [Nat.mul_comm (y.val / r) r]; exact (Nat.div_add_mod y.val r).symm
    have hx_m : x.val % r = ((x.val % r) / s) * s + (x.val % r) % s := by
      rw [Nat.mul_comm ((x.val % r) / s) s]; exact (Nat.div_add_mod (x.val % r) s).symm
    have hy_m : y.val % r = ((y.val % r) / s) * s + (y.val % r) % s := by
      rw [Nat.mul_comm ((y.val % r) / s) s]; exact (Nat.div_add_mod (y.val % r) s).symm
    have hxr : x.val % r < r := Nat.mod_lt _ hr0
    have hyr : y.val % r < r := Nat.mod_lt _ hr0
    simp only [idx, Fin.lt_def]
    constructor
    · intro hlt
      by_cases hdiv : x.val / r = y.val / r
      · have hmod : x.val % r < y.val % r := by
          rw [hx_de, hy_de, hdiv] at hlt; omega
        have hquo : (x.val % r) / s < (y.val % r) / s := by
          by_contra hge
          have hm := Nat.mul_le_mul_right s (not_lt.mp hge)
          omega
        rw [hdiv]
        omega
      · have hdiv_lt : x.val / r < y.val / r := by
          by_contra hge
          have hgt : y.val / r + 1 ≤ x.val / r := by omega
          have hm := Nat.mul_le_mul_right r hgt
          rw [Nat.succ_mul] at hm
          omega
        have hm := Nat.mul_le_mul_right q (show x.val / r + 1 ≤ y.val / r by omega)
        rw [Nat.succ_mul] at hm
        exact lt_of_lt_of_le (Nat.add_lt_add_left hxq ((x.val / r) * q))
          (le_trans hm (Nat.le_add_right _ _))
    · intro hlt
      by_cases hdiv : x.val / r = y.val / r
      · have hquo : (x.val % r) / s < (y.val % r) / s := by
          rw [hdiv] at hlt; omega
        have hmod : x.val % r < y.val % r := by
          have hm := Nat.mul_le_mul_right s (show (x.val % r) / s + 1 ≤ (y.val % r) / s by omega)
          rw [Nat.succ_mul] at hm
          omega
        rw [hx_de, hy_de, hdiv]
        omega
      · have hdiv_lt : x.val / r < y.val / r := by
          by_contra hge
          have hm := Nat.mul_le_mul_right q (show y.val / r + 1 ≤ x.val / r by omega)
          rw [Nat.succ_mul] at hm
          exact absurd hlt (not_lt_of_ge (le_trans (le_of_lt (Nat.add_lt_add_left hyq _))
            (le_trans hm (Nat.le_add_right _ _))))
        have hm := Nat.mul_le_mul_right r (show x.val / r + 1 ≤ y.val / r by omega)
        rw [Nat.succ_mul] at hm
        omega
  have hlt_card : idx j < s * q := by
    have hjc : j.val / r < s := Nat.div_lt_of_lt_mul j.isLt
    have hjq : (j.val % r) / s < q :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (hq ▸ Nat.mod_lt j.val hr0) (mul_comm q s))
    dsimp only [idx]
    have hm := Nat.mul_le_mul_right q (show j.val / r + 1 ≤ s by omega)
    rw [Nat.succ_mul] at hm
    omega
  have hbij : (Finset.univ.filter fun x : Fin (r * s) =>
        (x.val % r) % s = p ∧ x < j).card = (Finset.range (idx j)).card := by
    refine Finset.card_bij (fun x _ => idx x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_range]
      exact (hlt_eq hx.2.1).mp hx.2.2
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_filter] at hx₁ hx₂
      rcases lt_trichotomy x₁ x₂ with h1 | rfl | h2
      · exact absurd ((hlt_eq (hx₁.2.1.trans hx₂.2.1.symm)).mp h1) (by omega)
      · rfl
      · exact absurd ((hlt_eq (hx₂.2.1.trans hx₁.2.1.symm)).mp h2) (by omega)
    · intro m hm
      rw [Finset.mem_range] at hm
      have hm_lt : m < s * q := hm.trans hlt_card
      have hc : m / q < s := Nat.div_lt_of_lt_mul (mul_comm q s ▸ hm_lt)
      have hu : m % q < q := Nat.mod_lt _ hq0
      have hrow : (m % q) * s + p < r := by
        have hms := Nat.mul_le_mul_right s (show m % q + 1 ≤ q by omega)
        rw [Nat.succ_mul, ← hq] at hms
        omega
      let x : Fin (r * s) := ⟨(m / q) * r + ((m % q) * s + p), by
        have hmr := Nat.mul_le_mul_right r (show m / q + 1 ≤ s by omega)
        rw [Nat.succ_mul, mul_comm s r] at hmr
        omega⟩
      have hxdiv : x.val / r = m / q := by
        dsimp [x]
        rw [add_comm, Nat.add_mul_div_right _ _ hr0, Nat.div_eq_of_lt hrow, zero_add]
      have hxmod : x.val % r = (m % q) * s + p := by
        dsimp [x]
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrow]
      have hxp : (x.val % r) % s = p := by
        rw [hxmod, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
      have hxidx : idx x = m := by
        dsimp [idx]
        rw [hxdiv, hxmod, add_comm ((m % q) * s) p, Nat.add_mul_div_right _ _ hs,
          Nat.div_eq_of_lt hp, zero_add]
        have hdm := Nat.div_add_mod m q
        rw [mul_comm] at hdm
        omega
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp, (hlt_eq hxp).mpr ?_⟩, hxidx⟩
      omega
  rw [hbij, Finset.card_range]

private lemma halfShift_split_exists {r s : ℕ} (hr0 : 0 < r) (b₃ : Fin (r * s) → Bool)
    (y : ℕ → ℕ) (hb₃_iff : ∀ j : Fin (r * s), b₃ j = false ↔ j.val % r < y (j.val / r))
    (Q : ℕ) (hcol_lt_Q : ∀ c < Q, y c = r) (hcol_ge_Q2 : ∀ c, Q + 2 ≤ c → y c = 0)
    (hcases : (y (Q + 1) = 0) ∨ (r - r / 2 ≤ y Q ∧ y (Q + 1) ≤ r / 2)) :
    ∃ M : ℕ,
      (∀ j : Fin (r * s), (j.val + r / 2) / r < M → b₃ j = false) ∧
      (∀ j : Fin (r * s), M < (j.val + r / 2) / r → b₃ j = true) := by
  have hj_lt_mul_iff : ∀ j k : ℕ, (j + r / 2) / r < k ↔ j + r / 2 < k * r :=
    fun j k => Nat.div_lt_iff_lt_mul hr0
  have hj_ge_mul_iff : ∀ j k : ℕ, k ≤ (j + r / 2) / r ↔ k * r ≤ j + r / 2 :=
    fun j k => Nat.le_div_iff_mul_le hr0
  have hdiv_lt_of : ∀ (j : Fin (r * s)) (k : ℕ), j.val + r / 2 < k * r → j.val / r < k := by
    intro j k hj
    by_contra hge
    have hm := Nat.mul_le_mul_right r (not_lt.mp hge)
    have hjdm := Nat.div_add_mod j.val r
    rw [mul_comm] at hjdm
    omega
  have hle_div_of : ∀ (j : Fin (r * s)) (k : ℕ),
      (k + 1) * r ≤ j.val + r / 2 → k ≤ j.val / r := by
    intro j k hj
    have hsucc : (k + 1) * r = k * r + r := Nat.succ_mul k r
    by_contra hlt
    have hm := Nat.mul_le_mul_right r (show j.val / r + 1 ≤ k by omega)
    rw [Nat.succ_mul] at hm
    have hjdm := Nat.div_add_mod j.val r
    have hjmod := Nat.mod_lt j.val hr0
    rw [mul_comm] at hjdm
    omega
  rcases hcases with hyQ1 | ⟨hyQ_ge, hyQ1_le⟩
  · by_cases hyQ : y Q ≤ r - r / 2
    · refine ⟨Q, fun j hj => ?_, fun j hj => ?_⟩
      · rw [hj_lt_mul_iff] at hj
        have hjc := hdiv_lt_of j Q hj
        rw [hb₃_iff, hcol_lt_Q _ hjc]
        exact Nat.mod_lt j.val hr0
      · have hjge : (Q + 1) * r ≤ j.val + r / 2 := (hj_ge_mul_iff j.val (Q + 1)).mp hj
        rw [← Bool.not_eq_false, hb₃_iff, not_lt]
        have hjc := hle_div_of j Q hjge
        rcases eq_or_lt_of_le hjc with heq | hgt
        · have hjdm := Nat.div_add_mod j.val r
          have hsucc : (Q + 1) * r = Q * r + r := Nat.succ_mul Q r
          rw [← heq, mul_comm] at hjdm
          have hmod : r - r / 2 ≤ j.val % r := by omega
          rw [← heq]
          omega
        · have hgt' : Q + 1 ≤ j.val / r := hgt
          rcases eq_or_lt_of_le hgt' with heq1 | hgt1
          · rw [← heq1, hyQ1]
            exact Nat.zero_le _
          · rw [hcol_ge_Q2 _ hgt1]
            exact Nat.zero_le _
    · refine ⟨Q + 1, fun j hj => ?_, fun j hj => ?_⟩
      · rw [hj_lt_mul_iff] at hj
        have hjc : j.val / r ≤ Q := Nat.le_of_lt_succ (hdiv_lt_of j (Q + 1) hj)
        rcases lt_or_eq_of_le hjc with hlt | heq
        · rw [hb₃_iff, hcol_lt_Q _ hlt]
          exact Nat.mod_lt j.val hr0
        · have hjdm := Nat.div_add_mod j.val r
          have hsucc : (Q + 1) * r = Q * r + r := Nat.succ_mul Q r
          rw [heq, mul_comm] at hjdm
          have hmod : j.val % r < r - r / 2 := by omega
          rw [hb₃_iff, heq]
          omega
      · have hjge : (Q + 2) * r ≤ j.val + r / 2 := (hj_ge_mul_iff j.val (Q + 2)).mp hj
        rw [← Bool.not_eq_false, hb₃_iff, not_lt]
        have hjc := hle_div_of j (Q + 1) hjge
        rcases eq_or_lt_of_le hjc with heq | hgt
        · rw [← heq, hyQ1]
          exact Nat.zero_le _
        · rw [hcol_ge_Q2 _ hgt]
          exact Nat.zero_le _
  · refine ⟨Q + 1, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hj_lt_mul_iff] at hj
      have hjc : j.val / r ≤ Q := Nat.le_of_lt_succ (hdiv_lt_of j (Q + 1) hj)
      rcases lt_or_eq_of_le hjc with hlt | heq
      · rw [hb₃_iff, hcol_lt_Q _ hlt]
        exact Nat.mod_lt j.val hr0
      · have hjdm := Nat.div_add_mod j.val r
        have hsucc : (Q + 1) * r = Q * r + r := Nat.succ_mul Q r
        rw [heq, mul_comm] at hjdm
        have hmod : j.val % r < r - r / 2 := by omega
        rw [hb₃_iff, heq]
        omega
    · have hjge : (Q + 2) * r ≤ j.val + r / 2 := (hj_ge_mul_iff j.val (Q + 2)).mp hj
      rw [← Bool.not_eq_false, hb₃_iff, not_lt]
      have hjc := hle_div_of j (Q + 1) hjge
      rcases eq_or_lt_of_le hjc with heq | hgt
      · have hjdm := Nat.div_add_mod j.val r
        have hsucc : (Q + 2) * r = (Q + 1) * r + r := Nat.succ_mul (Q + 1) r
        rw [← heq, mul_comm] at hjdm
        have hmod : r - r / 2 ≤ j.val % r := by omega
        have hy_le' : y (Q + 1) ≤ r - r / 2 := by omega
        rw [← heq]
        omega
      · rw [hcol_ge_Q2 _ hgt]
        exact Nat.zero_le _

/-- **ColumnSort Correctness**: For `1 ≤ s`, `s ∣ r`, and `2 * s ^ 2 ≤ r`, `columnSort4 r s` is a
valid sorting network on `r * s` wires. -/
theorem sorts_columnSort4 {r s : ℕ} (hs : 1 ≤ s) (hsr : s ∣ r) (hr : 2 * s ^ 2 ≤ r) :
    (columnSort4 r s).Sorts := by
  classical
  have hs0 : 0 < s := by omega
  have hr0 : 0 < r := by nlinarith
  obtain ⟨q, hq⟩ := hsr
  have hsq : 2 * s ≤ q := by nlinarith
  have hq0 : 0 < q := by omega
  rw [SortingNetwork.zero_one_principle]
  intro b
  let N := columnSort4 r s
  let b₁ := N.evalAt b ⟨1, by decide⟩
  let b₂ := N.evalAt b ⟨2, by decide⟩
  let b₃ := N.evalAt b ⟨3, by decide⟩
  let b₄ := N.output b
  have hb₁ : b₁ = applyLayer (N.layers ⟨0, by decide⟩) b := by
    simpa [b₁] using N.evalAt_succ b ⟨0, by decide⟩
  have hb₂ : b₂ = applyLayer (N.layers ⟨1, by decide⟩) b₁ := by
    simpa [b₂, b₁] using N.evalAt_succ b ⟨1, by decide⟩
  have hb₃ : b₃ = applyLayer (N.layers ⟨2, by decide⟩) b₂ := by
    simpa [b₃, b₂] using N.evalAt_succ b ⟨2, by decide⟩
  have hb₄ : b₄ = applyLayer (N.layers ⟨3, by decide⟩) b₃ := by
    change N.output b = _
    rw [N.output_eq_evalAt]
    simpa [b₃] using N.evalAt_succ b ⟨3, by decide⟩
  let z : ℕ → ℕ := fun c =>
    (Finset.univ.filter fun j : Fin (r * s) => j.val / r = c ∧ b j = false).card
  have hb₁_iff : ∀ j : Fin (r * s), b₁ j = false ↔ j.val % r < z (j.val / r) := by
    intro j
    rw [hb₁]
    change applyLayer (layerOfFun fun x : Fin (r * s) => x.val / r) b j = false ↔ _
    rw [applyLayer_layerOfFun_bool_eq_false_iff, rank_div_part hr0 j]
  let Z : ℕ → ℕ := fun p =>
    (Finset.univ.filter fun x : Fin (r * s) => (x.val % r) % s = p ∧ b₁ x = false).card
  have hb₂_iff : ∀ j : Fin (r * s),
      b₂ j = false ↔ (j.val / r) * q + (j.val % r) / s < Z ((j.val % r) % s) := by
    intro j
    rw [hb₂]
    change applyLayer (layerOfFun fun x : Fin (r * s) => (x.val % r) % s) b₁ j = false ↔ _
    rw [applyLayer_layerOfFun_bool_eq_false_iff,
      rank_transposed_part hs0 (hq.trans (mul_comm s q)) j]
  have hZ_sum : ∀ p : ℕ, p < s →
      Z p = ∑ c ∈ Finset.range s, ((Finset.range q).filter fun u => u * s + p < z c).card := by
    intro p hp
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => ⟨x.val / r, (x.val % r) / s⟩) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hc : x.val / r < s := Nat.div_lt_of_lt_mul x.isLt
      have hu : (x.val % r) / s < q :=
        Nat.div_lt_of_lt_mul
          (lt_of_lt_of_eq ((hq.trans (mul_comm s q)) ▸ Nat.mod_lt x.val hr0) (mul_comm q s))
      have hxb : x.val % r < z (x.val / r) := (hb₁_iff x).mp hx.2.2
      have hdm : ((x.val % r) / s) * s + p = x.val % r := by
        have h1 := Nat.div_add_mod (x.val % r) s
        rw [mul_comm, hx.2.1] at h1
        exact h1
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hc,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, by rw [hdm]; exact hxb⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_filter] at hx₁ hx₂
      have hfst := congrArg Sigma.fst heq
      have hsnd := congrArg Sigma.snd heq
      dsimp at hfst hsnd
      have hm1 := Nat.div_add_mod (x₁.val % r) s
      have hm2 := Nat.div_add_mod (x₂.val % r) s
      have hn1 := Nat.div_add_mod x₁.val r
      have hn2 := Nat.div_add_mod x₂.val r
      have hmod : x₁.val % r = x₂.val % r := by
        rw [← hm1, ← hm2, hsnd, hx₁.2.1, hx₂.2.1]
      exact Fin.ext (by rw [← hn1, ← hn2, hfst, hmod])
    · rintro ⟨c, u⟩ hcu
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hcu
      obtain ⟨hc, hu, hlt⟩ := hcu
      have hrow : u * s + p < r := by nlinarith
      let x : Fin (r * s) := ⟨c * r + (u * s + p), by nlinarith⟩
      have hxdiv : x.val / r = c := by
        dsimp [x]
        rw [add_comm, Nat.add_mul_div_right _ _ hr0, Nat.div_eq_of_lt hrow, zero_add]
      have hxmod : x.val % r = u * s + p := by
        dsimp [x]
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrow]
      have hxp : (x.val % r) % s = p := by
        rw [hxmod, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
      have hxb₁ : b₁ x = false := (hb₁_iff x).mpr (by rw [hxdiv, hxmod]; exact hlt)
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp, hxb₁⟩, ?_⟩
      ext
      · dsimp; exact hxdiv
      · dsimp
        rw [hxmod, add_comm, Nat.add_mul_div_right _ _ hs0, Nat.div_eq_of_lt hp, zero_add]
  have hZ_lower : ∀ p : ℕ, p < s → Z (s - 1) ≤ Z p := by
    intro p hp
    rw [hZ_sum (s - 1) (by omega), hZ_sum p hp]
    refine Finset.sum_le_sum fun c _ => Finset.card_le_card fun u hu => ?_
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, by omega⟩
  have hZ_upper : ∀ p : ℕ, p < s → Z p ≤ Z (s - 1) + s := by
    intro p hp
    rw [hZ_sum (s - 1) (by omega), hZ_sum p hp]
    have hstep : ∀ c ∈ Finset.range s,
        ((Finset.range q).filter fun u => u * s + p < z c).card ≤
          ((Finset.range q).filter fun u => u * s + (s - 1) < z c).card + 1 := by
      intro c _
      have hsub : ((Finset.range q).filter fun u => u * s + p < z c) ⊆
          insert 0 (((Finset.range q).filter fun u => u * s + (s - 1) < z c).image
            fun u' => u' + 1) := by
        intro u hu
        rw [Finset.mem_filter, Finset.mem_range] at hu
        rw [Finset.mem_insert, Finset.mem_image]
        rcases eq_or_ne u 0 with rfl | hu0
        · exact Or.inl rfl
        · have h1 : (u - 1) * s + s = u * s := by
            rw [← Nat.succ_mul]
            congr 1
            omega
          refine Or.inr ⟨u - 1, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      calc
        ((Finset.range q).filter fun u => u * s + p < z c).card
            ≤ (insert 0 (((Finset.range q).filter fun u => u * s + (s - 1) < z c).image
                fun u' => u' + 1)).card := Finset.card_le_card hsub
        _ ≤ (((Finset.range q).filter fun u => u * s + (s - 1) < z c).image
                fun u' => u' + 1).card + 1 := Finset.card_insert_le _ _
        _ ≤ ((Finset.range q).filter fun u => u * s + (s - 1) < z c).card + 1 :=
              Nat.add_le_add_right Finset.card_image_le 1
    calc
      ∑ c ∈ Finset.range s, ((Finset.range q).filter fun u => u * s + p < z c).card
          ≤ ∑ c ∈ Finset.range s,
              (((Finset.range q).filter fun u => u * s + (s - 1) < z c).card + 1) :=
            Finset.sum_le_sum hstep
      _ = (∑ c ∈ Finset.range s,
              ((Finset.range q).filter fun u => u * s + (s - 1) < z c).card) + s := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
              mul_one]
  let y : ℕ → ℕ := fun c =>
    (Finset.univ.filter fun j : Fin (r * s) => j.val / r = c ∧ b₂ j = false).card
  have hb₃_iff : ∀ j : Fin (r * s), b₃ j = false ↔ j.val % r < y (j.val / r) := by
    intro j
    rw [hb₃]
    change applyLayer (layerOfFun fun x : Fin (r * s) => x.val / r) b₂ j = false ↔ _
    rw [applyLayer_layerOfFun_bool_eq_false_iff, rank_div_part hr0 j]
  have hy_sum : ∀ c : ℕ, c < s →
      y c = ∑ p ∈ Finset.range s, ((Finset.range q).filter fun u => c * q + u < Z p).card := by
    intro c hc
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun j _ => ⟨(j.val % r) % s, (j.val % r) / s⟩) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      have hp : (j.val % r) % s < s := Nat.mod_lt _ hs0
      have hu : (j.val % r) / s < q :=
        Nat.div_lt_of_lt_mul
          (lt_of_lt_of_eq ((hq.trans (mul_comm s q)) ▸ Nat.mod_lt j.val hr0) (mul_comm q s))
      have hjb : (j.val / r) * q + (j.val % r) / s < Z ((j.val % r) % s) :=
        (hb₂_iff j).mp hj.2.2
      rw [hj.2.1] at hjb
      exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hp,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hjb⟩⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_filter] at hj₁ hj₂
      have hfst := congrArg Sigma.fst heq
      have hsnd := congrArg Sigma.snd heq
      dsimp at hfst hsnd
      have hm1 := Nat.div_add_mod (j₁.val % r) s
      have hm2 := Nat.div_add_mod (j₂.val % r) s
      have hn1 := Nat.div_add_mod j₁.val r
      have hn2 := Nat.div_add_mod j₂.val r
      have hmod : j₁.val % r = j₂.val % r := by rw [← hm1, ← hm2, hfst, hsnd]
      exact Fin.ext (by rw [← hn1, ← hn2, hj₁.2.1, hj₂.2.1, hmod])
    · rintro ⟨p, u⟩ hpu
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hpu
      obtain ⟨hp, hu, hlt⟩ := hpu
      have hrow : u * s + p < r := by nlinarith
      let j : Fin (r * s) := ⟨c * r + (u * s + p), by nlinarith⟩
      have hjdiv : j.val / r = c := by
        dsimp [j]
        rw [add_comm, Nat.add_mul_div_right _ _ hr0, Nat.div_eq_of_lt hrow, zero_add]
      have hjmod : j.val % r = u * s + p := by
        dsimp [j]
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrow]
      have hjp : (j.val % r) % s = p := by
        rw [hjmod, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
      have hjquo : (j.val % r) / s = u := by
        rw [hjmod, add_comm, Nat.add_mul_div_right _ _ hs0, Nat.div_eq_of_lt hp, zero_add]
      have hjb₂ : b₂ j = false := (hb₂_iff j).mpr (by rw [hjdiv, hjquo, hjp]; exact hlt)
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjdiv, hjb₂⟩, ?_⟩
      exact Sigma.ext hjp (heq_of_eq hjquo)
  have hZs_le_r : Z (s - 1) ≤ r := by
    have hsub : Finset.univ.filter
        (fun x : Fin (r * s) => (x.val % r) % s = s - 1 ∧ b₁ x = false) ⊆
        Finset.univ.filter (fun x : Fin (r * s) => (x.val % r) % s = s - 1) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
    have hcard1 : (Finset.univ.filter fun x : Fin (r * s) => (x.val % r) % s = s - 1).card ≤
        r := by
      have := arity_columnSort4_le ⟨q, hq⟩ hr0
      rw [SortingNetwork.arity_le_iff] at this
      have hlayer := this ⟨1, by decide⟩
      by_cases hne : (Finset.univ.filter fun x : Fin (r * s) =>
          (x.val % r) % s = s - 1).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        rw [Finset.mem_filter] at hx₀
        have hpart : Finset.univ.filter (fun x : Fin (r * s) => (x.val % r) % s = s - 1) ∈
            (N.layers ⟨1, by decide⟩).parts := by
          have hx_eq : Finset.univ.filter (fun x : Fin (r * s) => (x.val % r) % s = s - 1) =
              (layerOfFun fun x : Fin (r * s) => (x.val % r) % s).part x₀ := by
            rw [layerOfFun_part]
            ext x
            simp [hx₀.2]
          rw [hx_eq]
          exact (layerOfFun _).part_mem.mpr (Finset.mem_univ _)
        exact hlayer _ hpart
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    exact (Finset.card_le_card hsub).trans hcard1
  set Q := Z (s - 1) / q
  set rem := Z (s - 1) % q
  have hZ_dm : Z (s - 1) = Q * q + rem := by
    have hdm := Nat.div_add_mod (Z (s - 1)) q
    rw [mul_comm q Q] at hdm
    exact hdm.symm
  have hrem_lt : rem < q := Nat.mod_lt _ hq0
  have hcol_lt_Q : ∀ c : ℕ, c < Q → y c = r := by
    intro c hcQ
    have hcs : c < s := by
      have hQq : Q * q ≤ r := by omega
      have hsq' : r = s * q := by rw [hq, mul_comm]
      nlinarith
    rw [hy_sum c hcs]
    have hfull : ∀ p ∈ Finset.range s,
        ((Finset.range q).filter fun u => c * q + u < Z p).card = q := by
      intro p hp
      rw [Finset.mem_range] at hp
      have hZp := hZ_lower p hp
      have hfeq : (Finset.range q).filter (fun u => c * q + u < Z p) = Finset.range q := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
        intro hu
        have hcq : c * q + u < (c + 1) * q := by nlinarith
        have hcq2 : (c + 1) * q ≤ Q * q := Nat.mul_le_mul_right q hcQ
        omega
      rw [hfeq, Finset.card_range]
    rw [Finset.sum_congr rfl hfull, Finset.sum_const, Finset.card_range, smul_eq_mul, hq,
      mul_comm]
  have hcol_ge_Q2 : ∀ c : ℕ, Q + 2 ≤ c → y c = 0 := by
    intro c hcQ
    by_cases hcs : c < s
    · rw [hy_sum c hcs]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_range] at hp
      have hZp := hZ_upper p hp
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _
      have hle1 : Q * q + q + s ≤ (Q + 2) * q := by nlinarith
      have hle2 : (Q + 2) * q ≤ c * q := Nat.mul_le_mul_right q hcQ
      omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      rw [not_and]
      intro hdiv
      have hjc : j.val / r < s := Nat.div_lt_of_lt_mul j.isLt
      omega
  have hyQ1_zero_of : rem + s ≤ q → y (Q + 1) = 0 := by
    intro hrem_s
    by_cases hcs : Q + 1 < s
    · rw [hy_sum (Q + 1) hcs]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_range] at hp
      have hZp := hZ_upper p hp
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _
      have hle : Z p ≤ (Q + 1) * q := by nlinarith
      omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      rw [not_and]
      intro hdiv
      have hjc : j.val / r < s := Nat.div_lt_of_lt_mul j.isLt
      omega
  have hyQ_ge_of : q < rem + s → r - r / 2 ≤ y Q := by
    intro hq_lt
    have hQs : Q < s := by
      have hrem_pos : 0 < rem := by omega
      have hQq_lt : Q * q < s * q := by nlinarith
      nlinarith
    have hsub_true : (Finset.univ.filter fun j : Fin (r * s) =>
        j.val / r = Q ∧ b₂ j = true).card ≤ s * s := by
      have hbij : (Finset.univ.filter fun j : Fin (r * s) =>
          j.val / r = Q ∧ b₂ j = true).card =
          ∑ p ∈ Finset.range s,
            ((Finset.range q).filter fun u => Z p ≤ Q * q + u).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun j _ => ⟨(j.val % r) % s, (j.val % r) / s⟩) ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter] at hj
          have hp : (j.val % r) % s < s := Nat.mod_lt _ hs0
          have hu : (j.val % r) / s < q :=
            Nat.div_lt_of_lt_mul
              (lt_of_lt_of_eq ((hq.trans (mul_comm s q)) ▸ Nat.mod_lt j.val hr0) (mul_comm q s))
          have hnotf : ¬ (b₂ j = false) := by simp [hj.2.2]
          rw [hb₂_iff, not_lt, hj.2.1] at hnotf
          exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hp,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hnotf⟩⟩
        · intro j₁ hj₁ j₂ hj₂ heq
          rw [Finset.mem_filter] at hj₁ hj₂
          have hfst := congrArg Sigma.fst heq
          have hsnd := congrArg Sigma.snd heq
          dsimp at hfst hsnd
          have hm1 := Nat.div_add_mod (j₁.val % r) s
          have hm2 := Nat.div_add_mod (j₂.val % r) s
          have hn1 := Nat.div_add_mod j₁.val r
          have hn2 := Nat.div_add_mod j₂.val r
          have hmod : j₁.val % r = j₂.val % r := by rw [← hm1, ← hm2, hfst, hsnd]
          exact Fin.ext (by rw [← hn1, ← hn2, hj₁.2.1, hj₂.2.1, hmod])
        · rintro ⟨p, u⟩ hpu
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hpu
          obtain ⟨hp, hu, hle⟩ := hpu
          have hrow : u * s + p < r := by nlinarith
          let j : Fin (r * s) := ⟨Q * r + (u * s + p), by nlinarith⟩
          have hjdiv : j.val / r = Q := by
            dsimp [j]
            rw [add_comm, Nat.add_mul_div_right _ _ hr0, Nat.div_eq_of_lt hrow, zero_add]
          have hjmod : j.val % r = u * s + p := by
            dsimp [j]
            rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrow]
          have hjp : (j.val % r) % s = p := by
            rw [hjmod, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
          have hjquo : (j.val % r) / s = u := by
            rw [hjmod, add_comm, Nat.add_mul_div_right _ _ hs0, Nat.div_eq_of_lt hp, zero_add]
          have hjb₂ : b₂ j = true := by
            rw [← Bool.not_eq_false, hb₂_iff, not_lt, hjdiv, hjquo, hjp]
            exact hle
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjdiv, hjb₂⟩, ?_⟩
          exact Sigma.ext hjp (heq_of_eq hjquo)
      rw [hbij]
      have hle_sum : ∀ p ∈ Finset.range s,
          ((Finset.range q).filter fun u => Z p ≤ Q * q + u).card ≤ s := by
        intro p hp
        rw [Finset.mem_range] at hp
        have hZp := hZ_lower p hp
        have hsub : ((Finset.range q).filter fun u => Z p ≤ Q * q + u) ⊆
            (Finset.range s).image fun t => rem + t := by
          intro u hu
          rw [Finset.mem_filter, Finset.mem_range] at hu
          rw [Finset.mem_image]
          refine ⟨u - rem, Finset.mem_range.mpr ?_, ?_⟩
          · have : Q * q + rem ≤ Q * q + u := by omega
            omega
          · have : Q * q + rem ≤ Q * q + u := by omega
            omega
        exact (Finset.card_le_card hsub).trans
          (Finset.card_image_le.trans (Finset.card_range s).le)
      calc
        ∑ p ∈ Finset.range s, ((Finset.range q).filter fun u => Z p ≤ Q * q + u).card
            ≤ ∑ _p ∈ Finset.range s, s := Finset.sum_le_sum hle_sum
        _ = s * s := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hcol_card : (Finset.univ.filter fun j : Fin (r * s) => j.val / r = Q).card = r := by
      refine (Finset.card_bij
        (s := Finset.univ.filter fun j : Fin (r * s) => j.val / r = Q)
        (t := Finset.range r)
        (fun j _ => j.val % r)
        (fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hr0))
        (fun j₁ hj₁ j₂ hj₂ heq => by
          rw [Finset.mem_filter] at hj₁ hj₂
          have h1 := Nat.div_add_mod j₁.val r
          have h2 := Nat.div_add_mod j₂.val r
          exact Fin.ext (by rw [← h1, ← h2, hj₁.2, hj₂.2, heq]))
        (fun u hu => by
          rw [Finset.mem_range] at hu
          let j : Fin (r * s) := ⟨Q * r + u, by
            have hQr : (Q + 1) * r ≤ s * r := Nat.mul_le_mul_right r hQs
            nlinarith⟩
          have hjdiv : j.val / r = Q := by
            dsimp [j]
            rw [add_comm, Nat.add_mul_div_right _ _ hr0, Nat.div_eq_of_lt hu, zero_add]
          have hjmod : j.val % r = u := by
            dsimp [j]
            rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjdiv⟩, hjmod⟩)).trans
        (Finset.card_range r)
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun j : Fin (r * s) => j.val / r = Q)
      (p := fun j => b₂ j = false)
    have hfalse_eq : (Finset.univ.filter fun j : Fin (r * s) => j.val / r = Q).filter
        (fun j => b₂ j = false) =
        Finset.univ.filter fun j : Fin (r * s) => j.val / r = Q ∧ b₂ j = false := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have htrue_eq : (Finset.univ.filter fun j : Fin (r * s) => j.val / r = Q).filter
        (fun j => ¬ b₂ j = false) =
        Finset.univ.filter fun j : Fin (r * s) => j.val / r = Q ∧ b₂ j = true := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_false]
    rw [hfalse_eq, htrue_eq, hcol_card] at hsplit
    change y Q + (Finset.univ.filter fun j : Fin (r * s) =>
        j.val / r = Q ∧ b₂ j = true).card = r at hsplit
    have hss : s * s ≤ r / 2 := by
      have : s ^ 2 = s * s := sq s
      omega
    omega
  have hyQ1_le_of : q < rem + s → y (Q + 1) ≤ r / 2 := by
    intro hq_lt
    by_cases hQ1s : Q + 1 < s
    · rw [hy_sum (Q + 1) hQ1s]
      have hle_sum : ∀ p ∈ Finset.range s,
          ((Finset.range q).filter fun u => (Q + 1) * q + u < Z p).card ≤ s := by
        intro p hp
        rw [Finset.mem_range] at hp
        have hZp := hZ_upper p hp
        have hsub : ((Finset.range q).filter fun u => (Q + 1) * q + u < Z p) ⊆
            Finset.range s := by
          intro u hu
          rw [Finset.mem_filter] at hu
          rw [Finset.mem_range]
          have hmul1 : (Q + 1) * q = Q * q + q := by ring
          have hlt1 : Q * q + q + u < Q * q + rem + s := by linarith [hu.2, hZp]
          linarith
        exact (Finset.card_le_card hsub).trans (Finset.card_range s).le
      calc
        ∑ p ∈ Finset.range s, ((Finset.range q).filter fun u => (Q + 1) * q + u < Z p).card
            ≤ ∑ _p ∈ Finset.range s, s := Finset.sum_le_sum hle_sum
        _ = s * s := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ r / 2 := by
          have : s ^ 2 = s * s := sq s
          omega
    · have hy0 : y (Q + 1) = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _
        rw [not_and]
        intro hdiv
        have hjc : j.val / r < s := Nat.div_lt_of_lt_mul j.isLt
        omega
      omega
  have hcases : (y (Q + 1) = 0) ∨ (r - r / 2 ≤ y Q ∧ y (Q + 1) ≤ r / 2) := by
    by_cases hrem_s : rem + s ≤ q
    · exact Or.inl (hyQ1_zero_of hrem_s)
    · have hq_lt := not_le.mp hrem_s
      exact Or.inr ⟨hyQ_ge_of hq_lt, hyQ1_le_of hq_lt⟩
  obtain ⟨M, hM_lt, hM_gt⟩ := halfShift_split_exists hr0 b₃ y hb₃_iff Q hcol_lt_Q hcol_ge_Q2 hcases
  have hb₄_lt : ∀ j : Fin (r * s), (j.val + r / 2) / r < M → b₄ j = false := by
    intro j hj
    rw [hb₄]
    change applyLayer (layerOfFun fun x : Fin (r * s) => (x.val + r / 2) / r) b₃ j = false
    rw [applyLayer_layerOfFun_bool_eq_false_iff]
    have hsub : (Finset.univ.filter fun x : Fin (r * s) =>
        (x.val + r / 2) / r = (j.val + r / 2) / r ∧ x < j) ⊂
        Finset.univ.filter fun x : Fin (r * s) =>
          (x.val + r / 2) / r = (j.val + r / 2) / r ∧ b₃ x = false := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hM_lt j hj⟩, ?_⟩
        simp
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, hx.2.1, hM_lt x ?_⟩
        rw [hx.2.1]
        exact hj
    exact Finset.card_lt_card hsub
  have hb₄_gt : ∀ j : Fin (r * s), M < (j.val + r / 2) / r → b₄ j = true := by
    intro j hj
    rw [← Bool.not_eq_false, hb₄]
    change ¬ applyLayer (layerOfFun fun x : Fin (r * s) => (x.val + r / 2) / r) b₃ j = false
    rw [applyLayer_layerOfFun_bool_eq_false_iff, not_lt]
    refine Finset.card_le_card fun x hx => ?_
    rw [Finset.mem_filter] at hx
    have htrue : b₃ x = true := hM_gt x (by rw [hx.2.1]; exact hj)
    simp [htrue] at hx
  intro j₁ j₂ hj₁₂
  change b₄ j₁ ≤ b₄ j₂
  have hf_le : (j₁.val + r / 2) / r ≤ (j₂.val + r / 2) / r :=
    Nat.div_le_div_right (Nat.add_le_add_right (Fin.le_iff_val_le_val.mp hj₁₂) _)
  rcases lt_or_eq_of_le hf_le with hlt | heq
  · by_cases h1 : (j₁.val + r / 2) / r < M
    · rw [hb₄_lt j₁ h1]
      exact Bool.false_le _
    · have h2 : M < (j₂.val + r / 2) / r := by omega
      rw [hb₄_gt j₂ h2]
      exact Bool.le_true _
  · have hP : (N.layers ⟨3, by decide⟩).part j₁ ∈ (N.layers ⟨3, by decide⟩).parts :=
      (N.layers ⟨3, by decide⟩).part_mem.mpr (Finset.mem_univ _)
    have hj₁_mem : j₁ ∈ (N.layers ⟨3, by decide⟩).part j₁ :=
      (N.layers ⟨3, by decide⟩).mem_part (Finset.mem_univ _)
    have hj₂_mem : j₂ ∈ (N.layers ⟨3, by decide⟩).part j₁ := by
      change j₂ ∈ (layerOfFun fun x : Fin (r * s) => (x.val + r / 2) / r).part j₁
      rw [layerOfFun_part, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, heq.symm⟩
    rw [hb₄]
    exact applyLayer_monotoneOn (N.layers ⟨3, by decide⟩) b₃ hP hj₁_mem hj₂_mem hj₁₂

/-- **Depth-4 Upper Bound**: For every `n`, there exists a depth-4 sorting network on `n` wires
with arity at most `8 * n ^ (2 / 3)`. -/
theorem exists_sorts_depth_four (n : ℕ) :
    ∃ N : SortingNetwork n 4, N.Sorts ∧ (N.arity : ℝ) ≤ 8 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨⟨fun _ => indiscreteLayer 0⟩, ?_, ?_⟩
    · rw [SortingNetwork.zero_one_principle]
      intro b i
      exact Fin.elim0 i
    · have ha : ({ layers := fun _ => indiscreteLayer 0 } : SortingNetwork 0 4).arity = 0 :=
        Nat.le_zero.mp (SortingNetwork.arity_le _)
      simp only [ha, Nat.cast_zero]
      positivity
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hex : ∃ s : ℕ, 1 ≤ s ∧ n ≤ 2 * s ^ 3 :=
    ⟨n, hn1, le_trans (Nat.le_self_pow (n := 3) (by decide) n) (by omega)⟩
  let s := Nat.find hex
  have hs_spec : 1 ≤ s ∧ n ≤ 2 * s ^ 3 := Nat.find_spec hex
  have hs1 : 1 ≤ s := hs_spec.1
  have hn_le : n ≤ 2 * s ^ 3 := hs_spec.2
  let r := 2 * s ^ 2
  have hsr : s ∣ r := ⟨2 * s, by dsimp [r]; ring⟩
  have hr : 2 * s ^ 2 ≤ r := le_rfl
  have hr0 : 0 < r := by dsimp [r]; nlinarith
  have hrs_ge : n ≤ r * s := by
    have : r * s = 2 * s ^ 3 := by dsimp [r]; ring
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hrs_ge
  let N0 := castWires hk (columnSort4 r s)
  have hN0_sorts : N0.Sorts := castWires_sorts hk (sorts_columnSort4 hs1 hsr hr)
  have hN0_arity : N0.arity ≤ r := by
    rw [castWires_arity hk]
    exact arity_columnSort4_le hsr hr0
  let N := restrictWires k N0
  refine ⟨N, restrictWires_sorts k hN0_sorts, ?_⟩
  have hN_le : N.arity ≤ 2 * s ^ 2 := (restrictWires_arity_le k N0).trans hN0_arity
  have hreal_le : (N.arity : ℝ) ≤ 2 * (s : ℝ) ^ 2 := by exact_mod_cast hN_le
  by_cases hs2 : s = 1
  · have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hrpow : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow hn_real (by positivity)
    rw [hs2] at hreal_le
    have h2 : (N.arity : ℝ) ≤ 2 := by simpa using hreal_le
    nlinarith
  · have hs_ge2 : 2 ≤ s := by omega
    have hs1_not : ¬ (1 ≤ s - 1 ∧ n ≤ 2 * (s - 1) ^ 3) :=
      Nat.find_min hex (by omega)
    have hlt_n : 2 * (s - 1) ^ 3 < n := by
      have : 1 ≤ s - 1 := by omega
      omega
    have hsm1_pow : ((s - 1 : ℕ) : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) := by
      have h1 : (2 * ((s - 1 : ℕ) : ℝ) ^ 3) < (n : ℝ) := by
        have hlt := Nat.cast_lt (α := ℝ).mpr hlt_n
        simpa [Nat.cast_mul, Nat.cast_pow] using hlt
      have h2 : (0 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) ^ 3 := by positivity
      have h3 : ((s - 1 : ℕ) : ℝ) ^ (3 : ℝ) = ((s - 1 : ℕ) : ℝ) ^ 3 := Real.rpow_natCast _ 3
      rw [h3]
      linarith
    have hsm1_rpow : ((s - 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have hnonneg : (0 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hpow_eq : ((s - 1 : ℕ) : ℝ) ^ 2 =
          (((s - 1 : ℕ) : ℝ) ^ (3 : ℝ)) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_mul hnonneg, show (3 : ℝ) * ((2 : ℝ) / 3) = 2 by ring, Real.rpow_two]
      rw [hpow_eq]
      exact Real.rpow_le_rpow (by positivity) hsm1_pow (by positivity)
    have hs_le_double : (s : ℝ) ≤ 2 * ((s - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : s ≤ 2 * (s - 1))
    calc
      (N.arity : ℝ) ≤ 2 * (s : ℝ) ^ 2 := hreal_le
      _ ≤ 2 * (2 * ((s - 1 : ℕ) : ℝ)) ^ 2 := by gcongr
      _ = 8 * ((s - 1 : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ 8 * (n : ℝ) ^ ((2 : ℝ) / 3) := by gcongr

end ColumnSort4

section ComparatorJoining

/-- `P'` coarsens `P` if every part of `P` is contained in a part of `P'`. -/
@[expose] def Coarsening {n : ℕ} (P P' : ComparatorLayer n) : Prop :=
  ∀ I ∈ P.parts, ∃ J ∈ P'.parts, I ⊆ J

private lemma coarsening_refl {n : ℕ} (P : ComparatorLayer n) : Coarsening P P :=
  fun I hI => ⟨I, hI, Finset.Subset.rfl⟩

private lemma coarsening_trans {n : ℕ} {P₁ P₂ P₃ : ComparatorLayer n}
    (h₁₂ : Coarsening P₁ P₂) (h₂₃ : Coarsening P₂ P₃) : Coarsening P₁ P₃ := by
  intro I hI
  obtain ⟨J, hJ, hIJ⟩ := h₁₂ I hI
  obtain ⟨K, hK, hJK⟩ := h₂₃ J hJ
  exact ⟨K, hK, hIJ.trans hJK⟩

/-- Replacing layer `0` by a coarsening `P₀'` preserves sorting correctness. -/
theorem sorts_replaceLayerZero_of_coarsening {n d : ℕ} (hd : 1 ≤ d) {N : SortingNetwork n d}
    (hN : N.Sorts) {P₀' : ComparatorLayer n} (hco : Coarsening (N.layers ⟨0, hd⟩) P₀') :
    ({ layers := fun a => if a = ⟨0, hd⟩ then P₀' else N.layers a } :
      SortingNetwork n d).Sorts := by
  rw [SortingNetwork.zero_one_principle] at hN ⊢
  let N' : SortingNetwork n d := ⟨fun a => if a = ⟨0, hd⟩ then P₀' else N.layers a⟩
  intro b
  let b₁ : Fin n → Bool := applyLayer P₀' b
  have hmono_P₀ : ∀ I ∈ (N.layers ⟨0, hd⟩).parts, MonotoneOn b₁ I := by
    intro I hI
    obtain ⟨J, hJ, hIJ⟩ := hco I hI
    exact (applyLayer_monotoneOn P₀' b hJ).mono hIJ
  have hfix : applyLayer (N.layers ⟨0, hd⟩) b₁ = b₁ :=
    applyLayer_eq_self_of_monotoneOn hmono_P₀
  have heval_eq : ∀ (a : Fin (d + 1)), 1 ≤ a.val → N'.evalAt b a = N.evalAt b₁ a := by
    intro a ha
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ha
    induction m generalizing a with
    | zero =>
      have ha1 : a = (⟨0, hd⟩ : Fin d).succ := Fin.ext (by simp; omega)
      have hcz : (⟨0, hd⟩ : Fin d).castSucc = 0 := rfl
      rw [ha1, N'.evalAt_succ, N.evalAt_succ, hcz, N'.evalAt_zero, N.evalAt_zero]
      simp only [N', ↓reduceIte]
      exact hfix.symm
    | succ m ih =>
      have ha_pos : 0 < a.val := by omega
      let a' : Fin d := ⟨a.val - 1, by omega⟩
      have ha'_succ : a'.succ = a := Fin.ext (by simp [a']; omega)
      have ha'_pos : 1 ≤ a'.castSucc.val := by simp [a']; omega
      have ha'_ne : a' ≠ ⟨0, hd⟩ := by
        intro heq
        have := congrArg Fin.val heq
        simp [a'] at this
        omega
      rw [← ha'_succ, N'.evalAt_succ, N.evalAt_succ, ih a'.castSucc ha'_pos (by simp [a']; omega)]
      simp only [N', ha'_ne, ↓reduceIte]
  have hlast : (1 : ℕ) ≤ (Fin.last d).val := by
    simp only [Fin.val_last]
    exact hd
  rw [N'.output_eq_evalAt, heval_eq (Fin.last d) hlast, ← N.output_eq_evalAt]
  exact hN b₁

private def mergeParts {n : ℕ} (P : ComparatorLayer n) (A B : Finset (Fin n))
    (hA : A ∈ P.parts) (hB : B ∈ P.parts) : ComparatorLayer n where
  parts := insert (A ∪ B) ((P.parts.erase A).erase B)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hXY
    rw [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase,
      Finset.mem_erase] at hX hY
    rcases hX with rfl | ⟨hXB, hXA, hXP⟩ <;> rcases hY with rfl | ⟨hYB, hYA, hYP⟩
    · exact absurd rfl hXY
    · exact Finset.disjoint_union_left.mpr
        ⟨P.disjoint hA hYP (Ne.symm hYA), P.disjoint hB hYP (Ne.symm hYB)⟩
    · exact Finset.disjoint_union_right.mpr
        ⟨P.disjoint hXP hA hXA, P.disjoint hXP hB hXB⟩
    · exact P.disjoint hXP hYP hXY
  sup_parts := by
    ext i
    simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
      iff_true]
    obtain ⟨I, hI, hiI⟩ := P.exists_mem (Finset.mem_univ i)
    by_cases hIA : I = A
    · exact ⟨A ∪ B, Or.inl rfl, Finset.mem_union_left B (hIA ▸ hiI)⟩
    · by_cases hIB : I = B
      · exact ⟨A ∪ B, Or.inl rfl, Finset.mem_union_right A (hIB ▸ hiI)⟩
      · exact ⟨I, Or.inr ⟨hIB, hIA, hI⟩, hiI⟩
  bot_notMem := by
    rw [Finset.mem_insert, Finset.mem_erase, Finset.mem_erase, not_or]
    refine ⟨?_, fun h => P.bot_notMem h.2.2⟩
    intro hbot
    have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hA)
    obtain ⟨x, hx⟩ := hAne
    have hmem : x ∈ (⊥ : Finset (Fin n)) := hbot ▸ Finset.mem_union_left B hx
    exact Finset.notMem_empty x hmem

private lemma coarsening_mergeParts {n : ℕ} (P : ComparatorLayer n) (A B : Finset (Fin n))
    (hA : A ∈ P.parts) (hB : B ∈ P.parts) :
    Coarsening P (mergeParts P A B hA hB) := by
  intro I hI
  change ∃ J ∈ insert (A ∪ B) ((P.parts.erase A).erase B), I ⊆ J
  by_cases hIA : I = A
  · exact ⟨A ∪ B, Finset.mem_insert_self _ _, hIA ▸ Finset.subset_union_left⟩
  · by_cases hIB : I = B
    · exact ⟨A ∪ B, Finset.mem_insert_self _ _, hIB ▸ Finset.subset_union_right⟩
    · exact ⟨I, Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hIB, Finset.mem_erase.mpr ⟨hIA, hI⟩⟩), Finset.Subset.rfl⟩

private lemma mergeParts_parts_card_lt {n : ℕ} (P : ComparatorLayer n) (A B : Finset (Fin n))
    (hA : A ∈ P.parts) (hB : B ∈ P.parts) (hAB : A ≠ B) :
    (mergeParts P A B hA hB).parts.card < P.parts.card := by
  change (insert (A ∪ B) ((P.parts.erase A).erase B)).card < P.parts.card
  have hnot : A ∪ B ∉ (P.parts.erase A).erase B := by
    intro hmem
    rw [Finset.mem_erase, Finset.mem_erase] at hmem
    have hdisj := P.disjoint hA hmem.2.2 (Ne.symm hmem.2.1)
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hA)
    exact Finset.disjoint_left.mp hdisj hx (Finset.mem_union_left B hx)
  rw [Finset.card_insert_of_notMem hnot,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hAB.symm, hB⟩),
    Finset.card_erase_of_mem hA]
  have hge2 : 2 ≤ P.parts.card := by
    have hpair : ({A, B} : Finset (Finset (Fin n))) ⊆ P.parts := by
      intro X hX
      rw [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl <;> assumption
    have h2 := Finset.card_le_card hpair
    rwa [Finset.card_pair hAB] at h2
  omega

private lemma sum_parts_card_eq {n : ℕ} (P : ComparatorLayer n) :
    ∑ I ∈ P.parts, I.card = n := by
  have huniv : (Finset.univ : Finset (Fin n)) = P.parts.biUnion id := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
    exact P.exists_mem (Finset.mem_univ i)
  have hcard := congrArg Finset.card huniv
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hcard
  · exact hcard.symm
  · intro A hA B hB hAB
    exact P.disjoint hA hB hAB

private lemma join_layer_aux {n t : ℕ} (ht : 0 < t) (h3t : 3 * t ≤ n) :
    ∀ m : ℕ, ∀ P : ComparatorLayer n, P.parts.card ≤ m → (∀ I ∈ P.parts, I.card < 2 * t) →
      ∃ P' : ComparatorLayer n, Coarsening P P' ∧
        ∀ J ∈ P'.parts, t ≤ J.card ∧ J.card ≤ 3 * t := by
  intro m
  induction m with
  | zero =>
    intro P hm _
    have hne : P.parts = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hm)
    have hsum := sum_parts_card_eq P
    rw [hne, Finset.sum_empty] at hsum
    omega
  | succ m ih =>
    intro P hm hlt2t
    let small := P.parts.filter fun I => I.card < t
    by_cases h0 : small.card = 0
    · refine ⟨P, coarsening_refl P, fun J hJ => ⟨?_, (hlt2t J hJ).le.trans (by omega)⟩⟩
      by_contra hlt
      have hmem : J ∈ small := Finset.mem_filter.mpr ⟨hJ, not_le.mp hlt⟩
      have hpos : 0 < small.card := Finset.card_pos.mpr ⟨J, hmem⟩
      omega
    · by_cases h2 : 2 ≤ small.card
      · obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp h2
        rw [Finset.mem_filter] at hA hB
        let P₁ := mergeParts P A B hA.1 hB.1
        have hm₁ : P₁.parts.card ≤ m :=
          Nat.le_of_lt_succ ((mergeParts_parts_card_lt P A B hA.1 hB.1 hAB).trans_le hm)
        have hlt₁ : ∀ I ∈ P₁.parts, I.card < 2 * t := by
          intro I hI
          change I ∈ insert (A ∪ B) ((P.parts.erase A).erase B) at hI
          rw [Finset.mem_insert] at hI
          rcases hI with rfl | hI
          · exact (Finset.card_union_le A B).trans_lt (by omega)
          · rw [Finset.mem_erase, Finset.mem_erase] at hI
            exact hlt2t I hI.2.2
        obtain ⟨P', hco, hbound⟩ := ih P₁ hm₁ hlt₁
        exact ⟨P', coarsening_trans (coarsening_mergeParts P A B hA.1 hB.1) hco, hbound⟩
      · have h1 : small.card = 1 := by omega
        obtain ⟨A, hAsmall⟩ := Finset.card_eq_one.mp h1
        have hAmem : A ∈ small := by rw [hAsmall]; exact Finset.mem_singleton_self _
        rw [Finset.mem_filter] at hAmem
        have hnot_single : (P.parts.erase A).Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          have hsub : P.parts = {A} := by
            ext I
            rw [Finset.mem_singleton]
            constructor
            · intro hI
              by_contra hIA
              have hmem : I ∈ P.parts.erase A := Finset.mem_erase.mpr ⟨hIA, hI⟩
              rw [hne] at hmem
              exact Finset.notMem_empty I hmem
            · rintro rfl; exact hAmem.1
          have hsum := sum_parts_card_eq P
          rw [hsub] at hsum
          simp only [Finset.sum_singleton] at hsum
          omega
        obtain ⟨B, hBer⟩ := hnot_single
        rw [Finset.mem_erase] at hBer
        have hBnot_small : B ∉ small := by
          intro hBsm
          rw [hAsmall, Finset.mem_singleton] at hBsm
          exact hBer.1 hBsm
        have hBt : t ≤ B.card := by
          by_contra hlt
          exact hBnot_small (Finset.mem_filter.mpr ⟨hBer.2, not_le.mp hlt⟩)
        let P₁ := mergeParts P A B hAmem.1 hBer.2
        refine ⟨P₁, coarsening_mergeParts P A B hAmem.1 hBer.2, fun J hJ => ?_⟩
        change J ∈ insert (A ∪ B) ((P.parts.erase A).erase B) at hJ
        rw [Finset.mem_insert] at hJ
        rcases hJ with rfl | hJ
        · refine ⟨hBt.trans (Finset.card_le_card Finset.subset_union_right), ?_⟩
          have hB2t := hlt2t B hBer.2
          exact (Finset.card_union_le A B).trans (by omega)
        · rw [Finset.mem_erase, Finset.mem_erase] at hJ
          have hJnot : J ∉ small := by
            intro hJsm
            rw [hAsmall, Finset.mem_singleton] at hJsm
            exact hJ.2.1 hJsm
          have hJt : t ≤ J.card := by
            by_contra hlt
            exact hJnot (Finset.mem_filter.mpr ⟨hJ.2.2, not_le.mp hlt⟩)
          exact ⟨hJt, (hlt2t J hJ.2.2).le.trans (by omega)⟩

/-- **Comparator Joining**: Given a sorting network `N` of depth `d ≥ 1` whose first layer has
arity at most `t` (`0 < t`, `3 * t ≤ n`), we can join parts in layer `0` (leaving layers `≥ 1`
unchanged) so that the resulting network `N'` still sorts and every layer-0 part has cardinality
between `t` and `3 * t`. -/
theorem joinFirstLayer {n d t : ℕ} (hd : 1 ≤ d) (ht : 0 < t) (h3t : 3 * t ≤ n)
    {N : SortingNetwork n d} (hN : N.Sorts)
    (h0 : layerArity (N.layers ⟨0, hd⟩) ≤ t) :
    ∃ N' : SortingNetwork n d, N'.Sorts ∧
      (∀ J ∈ (N'.layers ⟨0, hd⟩).parts, t ≤ J.card ∧ J.card ≤ 3 * t) ∧
      (∀ a : Fin d, a ≠ ⟨0, hd⟩ → N'.layers a = N.layers a) := by
  let P₀ := N.layers ⟨0, hd⟩
  have hlt2t : ∀ I ∈ P₀.parts, I.card < 2 * t := fun I hI =>
    ((card_le_layerArity hI).trans h0).trans_lt (by omega)
  obtain ⟨P₀', hco, hbound⟩ := join_layer_aux ht h3t P₀.parts.card P₀ le_rfl hlt2t
  let N' : SortingNetwork n d := ⟨fun a => if a = ⟨0, hd⟩ then P₀' else N.layers a⟩
  refine ⟨N', sorts_replaceLayerZero_of_coarsening hd hN hco, ?_, ?_⟩
  · intro J hJ
    simpa [N'] using hbound J hJ
  · intro a ha
    simp [N', ha]

end ComparatorJoining

end Papers.lipics_itcs_2023_43
