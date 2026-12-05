module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.Defs
public import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card

/-!
# Wrapped Beneš Networks, Split Cubic Bipartite Beneš Graphs, and Permutation Routing

This module develops the explicit graph families and permutation-routing theorems used for the
tight `rETH` lower bounds `f(k) · |G|^{o(k / log k)}` on triangle packings (`ℱ_{K_3}`) and
`P_2`-packings (`ℱ_{P_2}`):

1. **Hall's Matching Decomposition** (`exists_perm_of_regular_bipartite`): every `D`-regular
   bipartite multigraph on `Fin N × Fin N` (`D ≥ 1`) contains a perfect matching (permutation).
2. **Wrapped Beneš Network** `wBenes d` (`d ≥ 2`): an explicit 4-regular simple graph on
   `2 d · 2^d` vertices, with the **Beneš–Waksman Permutation Routing Theorem**
   (`exists_benes_routing`) proved by induction on `d` using Hall's theorem at `D = 2`.
3. **Split Wrapped Beneš Graph** `cbBenes d` (`d ≥ 2`): an explicit 3-regular bipartite simple
   graph on `4 d · 2^d` vertices.
4. **Canonical `lineGraph` and `subdivGraph` Constructions**, together with a unified
   `BenesRouter Q d` interface instantiated for both `subdivGraph (wBenes d)` (`6 d · 2^d`
   vertices) and `lineGraph (cbBenes d)` (`6 d · 2^d` vertices).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity

/-! ### 1. Hall's Matching Decomposition for Regular Bipartite Multigraphs -/

section HallDecomposition

/-- **Hall's Matching Theorem for Regular Bipartite Multigraphs**: if `M : Fin N → Fin N → ℕ` has
every row sum and every column sum equal to `D ≥ 1`, then there exists a permutation
`π : Equiv.Perm (Fin N)` such that `0 < M i (π i)` for every `i`. -/
theorem exists_perm_of_regular_bipartite {N D : ℕ} (hD : 1 ≤ D)
    (M : Fin N → Fin N → ℕ)
    (hrow : ∀ i, ∑ j : Fin N, M i j = D)
    (hcol : ∀ j, ∑ i : Fin N, M i j = D) :
    ∃ π : Equiv.Perm (Fin N), ∀ i : Fin N, 0 < M i (π i) := by
  classical
  let t : Fin N → Finset (Fin N) := fun i => Finset.univ.filter fun j => 0 < M i j
  have hhall : ∀ s : Finset (Fin N), s.card ≤ (s.biUnion t).card := by
    intro s
    let T := s.biUnion t
    have h1 : D * s.card = ∑ i ∈ s, ∑ j : Fin N, M i j := by
      simp only [hrow, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ i ∈ s, ∑ j : Fin N, M i j = ∑ i ∈ s, ∑ j ∈ T, M i j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      intro j _ hjT
      by_contra hne
      have hpos : 0 < M i j := Nat.pos_of_ne_zero hne
      exact hjT (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩⟩)
    have h3 : ∑ i ∈ s, ∑ j ∈ T, M i j ≤ ∑ j ∈ T, ∑ i : Fin N, M i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    have h4 : ∑ j ∈ T, ∑ i : Fin N, M i j = D * T.card := by
      simp only [hcol, Finset.sum_const, smul_eq_mul, mul_comm]
    have hmul : D * s.card ≤ D * T.card := by omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  have hf_bij : Function.Bijective f := (Finite.injective_iff_bijective).mp hf_inj
  refine ⟨Equiv.ofBijective f hf_bij, fun i => ?_⟩
  exact (Finset.mem_filter.mp (hf_mem i)).2

end HallDecomposition

/-! ### 2. Bit-Flip Arithmetic & Wrapped Beneš Network `wBenes` -/

section WrappedBenes

private theorem mul_add_div_eq {k x N : ℕ} (hx : x < N) : (k * N + x) / N = k := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.add_zero]

private theorem mul_add_mod_eq {k x N : ℕ} (hx : x < N) : (k * N + x) % N = x := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

private theorem succ_mod_pred_mod {s M : ℕ} (hM : 2 ≤ M) (hs : s < M) :
    ((s + 1) % M + M - 1) % M = s := by
  by_cases hlast : s + 1 = M
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have hlt : s + 1 < M := by omega
    rw [Nat.mod_eq_of_lt hlt, show s + 1 + M - 1 = s + M by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hs]

private theorem pred_mod_succ_mod {s M : ℕ} (hM : 2 ≤ M) (hs : s < M) :
    ((s + M - 1) % M + 1) % M = s := by
  by_cases hs0 : s = 0
  · rw [hs0, zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M),
      Nat.sub_add_cancel (by omega), Nat.mod_self]
  · have hsub : s + M - 1 = (s - 1) + M := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : s - 1 < M),
      Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hs]

/-- Flip bit `b` of a natural number `x`. -/
def flipBit (b x : ℕ) : ℕ :=
  if (x / 2 ^ b) % 2 = 0 then x + 2 ^ b else x - 2 ^ b

theorem flipBit_ne (b x : ℕ) : flipBit b x ≠ x := by
  unfold flipBit
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  split_ifs with h
  · omega
  · have hge : 1 ≤ x / 2 ^ b := Nat.pos_of_ne_zero fun h0 => h (by simp [h0])
    have hx : 2 ^ b ≤ x := by
      have := Nat.mul_le_mul_right (2 ^ b) hge
      have := Nat.div_mul_le_self x (2 ^ b)
      omega
    omega

theorem flipBit_invol (b x : ℕ) : flipBit b (flipBit b x) = x := by
  unfold flipBit
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  split_ifs with h1 h2 h2
  · rw [Nat.add_div_right _ hpos] at h2; omega
  · omega
  · have hge : 1 ≤ x / 2 ^ b := Nat.pos_of_ne_zero fun h0 => h1 (by simp [h0])
    have hx : 2 ^ b ≤ x := by
      have := Nat.mul_le_mul_right (2 ^ b) hge
      have := Nat.div_mul_le_self x (2 ^ b)
      omega
    omega
  · have hge : 1 ≤ x / 2 ^ b := Nat.pos_of_ne_zero fun h0 => h1 (by simp [h0])
    have hx : 2 ^ b ≤ x := by
      have := Nat.mul_le_mul_right (2 ^ b) hge
      have := Nat.div_mul_le_self x (2 ^ b)
      omega
    have hdiv : (x - 2 ^ b) / 2 ^ b = x / 2 ^ b - 1 := by
      have hsub : x = (x - 2 ^ b) + 2 ^ b := by omega
      have := Nat.add_div_right (x - 2 ^ b) hpos
      rw [← hsub] at this; omega
    rw [hdiv] at h2; omega

theorem flipBit_lt {d b x : ℕ} (hb : b < d) (hx : x < 2 ^ d) : flipBit b x < 2 ^ d := by
  unfold flipBit
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  split_ifs with h
  · have hdiv_lt : x / 2 ^ b < 2 ^ (d - b) := by
      rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, Nat.sub_add_cancel hb.le]
      exact hx
    have heven : 2 ∣ 2 ^ (d - b) := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d - b ≠ 0)
      rw [hr, pow_succ]; exact dvd_mul_left 2 _
    have hle : x / 2 ^ b + 1 < 2 ^ (d - b) := by
      obtain ⟨k, hk⟩ := heven
      omega
    have hlt : x + 2 ^ b < (x / 2 ^ b + 2) * 2 ^ b := by
      have := Nat.div_add_mod x (2 ^ b)
      have := Nat.mod_lt x hpos
      nlinarith
    have hle2 : (x / 2 ^ b + 2) * 2 ^ b ≤ 2 ^ (d - b) * 2 ^ b :=
      Nat.mul_le_mul_right _ (by omega)
    rw [← pow_add, Nat.sub_add_cancel hb.le] at hle2
    omega
  · omega

theorem flipBit_top {d x : ℕ} (hx : x < 2 ^ (d + 1)) :
    flipBit d x = if x < 2 ^ d then x + 2 ^ d else x - 2 ^ d := by
  unfold flipBit
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  by_cases hlt : x < 2 ^ d
  · have hdiv : x / 2 ^ d = 0 := Nat.div_eq_of_lt hlt
    simp [hdiv, hlt]
  · have hdiv : x / 2 ^ d = 1 := by
      have h1 : 1 ≤ x / 2 ^ d := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have h2 : x / 2 ^ d < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [pow_succ] at hx; omega)
      omega
    simp [hdiv, hlt]

theorem flipBit_add_pow {d b x : ℕ} (hb : b < d) :
    flipBit b (x + 2 ^ d) = flipBit b x + 2 ^ d := by
  unfold flipBit
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hdiv : (x + 2 ^ d) / 2 ^ b = x / 2 ^ b + 2 ^ (d - b) := by
    have hd : 2 ^ d = 2 ^ (d - b) * 2 ^ b := by rw [← pow_add, Nat.sub_add_cancel hb.le]
    rw [hd, Nat.add_mul_div_right _ _ hpos]
  have heven : 2 ^ (d - b) % 2 = 0 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d - b ≠ 0)
    rw [hr, pow_succ]; omega
  rw [hdiv]
  have hmod : (x / 2 ^ b + 2 ^ (d - b)) % 2 = (x / 2 ^ b) % 2 := by omega
  rw [hmod]
  split_ifs with h
  · omega
  · have hge : 1 ≤ x / 2 ^ b := Nat.pos_of_ne_zero fun h0 => h (by simp [h0])
    have hx : 2 ^ b ≤ x := by
      have := Nat.mul_le_mul_right (2 ^ b) hge
      have := Nat.div_mul_le_self x (2 ^ b)
      omega
    exact Nat.sub_add_comm hx

/-- Transition bit flipped at layer `s` of the `2 d`-stage Wrapped Beneš network `WBenes(d)`. -/
def benesBit (d s : ℕ) : ℕ :=
  if s < d then d - 1 - s
  else if s < 2 * d - 1 then s - d + 1
  else 0

theorem benesBit_lt {d s : ℕ} (hd : 1 ≤ d) : benesBit d s < d := by
  unfold benesBit; split_ifs <;> omega

theorem benesBit_succ_succ {d s : ℕ} (hs : s < 2 * d - 1) :
    benesBit (d + 1) (s + 1) = benesBit d s := by
  unfold benesBit; split_ifs <;> omega

theorem benesBit_succ_zero (d : ℕ) : benesBit (d + 1) 0 = d := by
  unfold benesBit; simp

theorem benesBit_succ_last {d : ℕ} (hd : 1 ≤ d) : benesBit (d + 1) (2 * d) = d := by
  unfold benesBit; split_ifs <;> omega

/-- **Beneš–Waksman Permutation Routing Theorem**: for every `d ≥ 1` and every permutation
`π : Equiv.Perm (Fin (2 ^ d))`, there is a sequence of permutations
`route : Fin (2 * d) → Equiv.Perm (Fin (2 ^ d))` starting at `route 0 = 1`, ending at
`route (2 d - 1) = π`, such that each step either preserves the wire index or flips bit
`benesBit d s`. -/
theorem exists_benes_routing : ∀ (d : ℕ) (hd : 1 ≤ d),
    ∀ π : Equiv.Perm (Fin (2 ^ d)),
      ∃ route : Fin (2 * d) → Equiv.Perm (Fin (2 ^ d)),
        route ⟨0, by omega⟩ = 1 ∧
        route ⟨2 * d - 1, by omega⟩ = π ∧
        ∀ (s : ℕ) (hs : s + 1 < 2 * d) (x : Fin (2 ^ d)),
          (route ⟨s + 1, hs⟩ x).1 = (route ⟨s, by omega⟩ x).1 ∨
          (route ⟨s + 1, hs⟩ x).1 = flipBit (benesBit d s) (route ⟨s, by omega⟩ x).1 := by
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      intro π
      refine ⟨fun s => if s.1 = 0 then 1 else π, by simp, by simp, fun s hs x => ?_⟩
      have hs0 : s = 0 := by omega
      subst hs0
      simp only [Nat.reduceAdd, Nat.zero_add, ↓reduceIte, one_ne_zero, Equiv.Perm.one_apply]
      have hx : x.1 < 2 := x.2
      have hπ : (π x).1 < 2 := (π x).2
      have hb : benesBit 1 0 = 0 := by unfold benesBit; simp
      rw [hb]
      unfold flipBit
      simp only [pow_zero, Nat.div_one]
      split_ifs <;> omega
    | succ d' =>
      set d := d' + 1
      have hd1 : 1 ≤ d := by omega
      intro π
      -- Pair up inputs and outputs modulo `2 ^ d`: `pairIdx z = z % 2 ^ d`.
      let N := 2 ^ d
      have hN : 0 < N := Nat.two_pow_pos d
      have h2N : 2 ^ (d + 1) = 2 * N := by rw [pow_succ, mul_comm]
      let lo (a : Fin N) : Fin (2 ^ (d + 1)) := ⟨a.1, by have := a.2; omega⟩
      let hi (a : Fin N) : Fin (2 ^ (d + 1)) := ⟨a.1 + N, by have := a.2; omega⟩
      let proj (z : Fin (2 ^ (d + 1))) : Fin N := ⟨z.1 % N, Nat.mod_lt _ hN⟩
      -- Build the 2-regular bipartite multigraph on `Fin N × Fin N`:
      -- for each input pair `a`, add edges to `proj (π (lo a))` and `proj (π (hi a))`.
      let M : Fin N → Fin N → ℕ := fun a b =>
        (if proj (π (lo a)) = b then 1 else 0) + (if proj (π (hi a)) = b then 1 else 0)
      have hrow : ∀ a : Fin N, ∑ b : Fin N, M a b = 2 := fun a => by
        simp only [M, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hcol : ∀ b : Fin N, ∑ a : Fin N, M a b = 2 := fun b => by
        -- Count preimages of `lo b` and `hi b` under `π`
        have hsplit : ∀ f : Fin (2 ^ (d + 1)) → ℕ,
            ∑ z : Fin (2 ^ (d + 1)), f z =
              (∑ a : Fin N, f (lo a)) + (∑ a : Fin N, f (hi a)) := fun f => by
          let e : Fin N ⊕ Fin N ≃ Fin (2 ^ (d + 1)) :=
            { toFun := Sum.elim lo hi
              invFun := fun z => if hz : z.1 < N then Sum.inl ⟨z.1, hz⟩
                else Sum.inr ⟨z.1 - N, by have := z.2; omega⟩
              left_inv := fun s => by
                cases s with
                | inl a => simp [lo, a.2]
                | inr a => simp [hi]
              right_inv := fun z => by
                by_cases hz : z.1 < N
                · simp [hz, lo]
                · simp only [hz, ↓reduceDIte, Sum.elim_inr, hi]; ext; dsimp only; omega }
          rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
          rfl
        have hMsum : ∑ a : Fin N, M a b =
            ∑ z : Fin (2 ^ (d + 1)), if proj (π z) = b then 1 else 0 := by
          rw [hsplit (fun z => if proj (π z) = b then 1 else 0), ← Finset.sum_add_distrib]
        rw [hMsum, Equiv.sum_comp π (fun w => if proj w = b then 1 else 0),
          hsplit (fun w => if proj w = b then 1 else 0)]
        have hlo : ∀ a : Fin N, proj (lo a) = a := fun a => Fin.ext (Nat.mod_eq_of_lt a.2)
        have hhi : ∀ a : Fin N, proj (hi a) = a := fun a => by
          apply Fin.ext; change (a.1 + N) % N = a.1
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
        simp only [hlo, hhi, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      obtain ⟨π₀, hπ₀⟩ := exists_perm_of_regular_bipartite (D := 2) (by decide) M hrow hcol
      -- For each `a : Fin N`, choose `sel a : Bool` so that `proj (π (pick a (sel a))) = π₀ a`
      let pick (a : Fin N) (bit : Bool) : Fin (2 ^ (d + 1)) := if bit then hi a else lo a
      let sel (a : Fin N) : Bool := if proj (π (lo a)) = π₀ a then false else true
      have hsel_top : ∀ a : Fin N, proj (π (pick a (sel a))) = π₀ a := fun a => by
        dsimp only [sel, pick]
        by_cases h : proj (π (lo a)) = π₀ a
        · simp [h]
        · simp only [h, ↓reduceIte]
          have hpos := hπ₀ a
          dsimp only [M] at hpos
          simp only [h, ↓reduceIte, zero_add] at hpos
          by_contra hne
          simp [hne] at hpos
      -- The complementary selection `pick a (!sel a)` projects to a second permutation `π₁`!
      let f₁ (a : Fin N) : Fin N := proj (π (pick a (!sel a)))
      have hf₁_bij : Function.Bijective f₁ := by
        have hcount : ∀ b : Fin N,
            (Finset.univ.filter fun a => f₁ a = b).card = 1 := fun b => by
          have htot : (∑ a : Fin N, if proj (π (pick a (sel a))) = b then 1 else 0) +
              (∑ a : Fin N, if f₁ a = b then 1 else 0) = 2 := by
            rw [← Finset.sum_add_distrib]
            have hpoint : ∀ a : Fin N,
                (if proj (π (pick a (sel a))) = b then 1 else 0) + (if f₁ a = b then 1 else 0) =
                  M a b := fun a => by
              dsimp only [f₁, pick, M]
              rcases Bool.eq_false_or_eq_true (sel a) with h | h <;> simp [h]
              omega
            simp_rw [hpoint]
            exact hcol b
          have h1' : (∑ a : Fin N, if proj (π (pick a (sel a))) = b then 1 else 0) = 1 := by
            simp_rw [hsel_top]
            have : (Finset.univ.filter fun a : Fin N => π₀ a = b) = {π₀.symm b} := by
              ext a; simp [Equiv.eq_symm_apply]
            rw [← Finset.card_filter, this, Finset.card_singleton]
          rw [h1', ← Finset.card_filter] at htot
          omega
        refine (Finite.injective_iff_bijective).mp fun a₁ a₂ hEq => ?_
        have hc := hcount (f₁ a₁)
        have h1 : a₁ ∈ Finset.univ.filter fun a => f₁ a = f₁ a₁ := by simp
        have h2 : a₂ ∈ Finset.univ.filter fun a => f₁ a = f₁ a₁ := by simp [hEq]
        exact Finset.card_le_one.mp (le_of_eq hc) a₁ h1 a₂ h2
      let π₁ : Equiv.Perm (Fin N) := Equiv.ofBijective f₁ hf₁_bij
      -- Define input switch `swIn` sending `pick a (sel a) ↦ lo a` and `pick a (!sel a) ↦ hi a`
      let swInFun : Fin (2 ^ (d + 1)) → Fin (2 ^ (d + 1)) := fun z =>
        let a := proj z
        if sel a then ⟨flipBit d z.1, flipBit_lt (by omega) z.2⟩ else z
      have hswIn_invol : Function.Involutive swInFun := fun z => by
        dsimp only [swInFun]
        by_cases hs : sel (proj z)
        · have hproj_flip : proj ⟨flipBit d z.1, flipBit_lt (by omega) z.2⟩ = proj z := by
            apply Fin.ext
            change flipBit d z.1 % N = z.1 % N
            rw [flipBit_top z.2]
            change (if z.1 < N then z.1 + N else z.1 - N) % N = z.1 % N
            split_ifs with hlt
            · rw [Nat.add_mod_right]
            · have hz : N ≤ z.1 := by omega
              have := Nat.sub_add_cancel hz
              have hmod : ((z.1 - N) + N) % N = (z.1 - N) % N := Nat.add_mod_right _ _
              rw [this] at hmod; exact hmod.symm
          simp only [hs, ↓reduceIte, hproj_flip]
          exact Fin.ext (flipBit_invol d z.1)
        · simp [hs]
      let swIn : Equiv.Perm (Fin (2 ^ (d + 1))) := hswIn_invol.toPerm swInFun
      have hswIn_lo : ∀ a : Fin N, swIn (lo a) = pick a (sel a) := fun a => by
        change swInFun (lo a) = pick a (sel a)
        have hpa : proj (lo a) = a := Fin.ext (Nat.mod_eq_of_lt a.2)
        dsimp only [swInFun, pick]
        rw [hpa]
        cases h : sel a with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          apply Fin.ext
          change flipBit d a.1 = a.1 + N
          rw [flipBit_top (lo a).2]
          simp only [lo, a.2, ↓reduceIte, N]
      have hswIn_hi : ∀ a : Fin N, swIn (hi a) = pick a (!sel a) := fun a => by
        change swInFun (hi a) = pick a (!sel a)
        have hpa : proj (hi a) = a := by
          apply Fin.ext; change (a.1 + N) % N = a.1
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
        dsimp only [swInFun, pick]
        rw [hpa]
        cases h : sel a with
        | false => simp
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          apply Fin.ext
          change flipBit d (a.1 + N) = a.1
          rw [flipBit_top (hi a).2]
          have hnot : ¬(a.1 + N < N) := by omega
          simp only [hi, hnot, ↓reduceIte, Nat.add_sub_cancel, N]
      -- Invoke induction hypothesis on `π₀` and `π₁`!
      obtain ⟨r₀, hr₀_0, hr₀_end, hr₀_step⟩ := ih hd1 π₀
      obtain ⟨r₁, hr₁_0, hr₁_end, hr₁_step⟩ := ih hd1 π₁
      let liftMid (k : Fin (2 * d)) : Equiv.Perm (Fin (2 ^ (d + 1))) :=
        { toFun := fun z =>
            if hz : z.1 < N then lo (r₀ k ⟨z.1, hz⟩)
            else hi (r₁ k ⟨z.1 - N, by have := z.2; omega⟩)
          invFun := fun z =>
            if hz : z.1 < N then lo ((r₀ k).symm ⟨z.1, hz⟩)
            else hi ((r₁ k).symm ⟨z.1 - N, by have := z.2; omega⟩)
          left_inv := fun z => by
            by_cases hz : z.1 < N
            · have hlt : (lo (r₀ k ⟨z.1, hz⟩)).1 < N := (r₀ k ⟨z.1, hz⟩).2
              simp only [hz, ↓reduceDIte, hlt]
              ext; simp [lo]
            · simp only [hz, ↓reduceDIte]
              have hz' : z.1 - N < N := by have := z.2; omega
              have hnot : ¬((hi (r₁ k ⟨z.1 - N, hz'⟩)).1 < N) := by
                dsimp [hi]; omega
              simp only [hnot, ↓reduceDIte]
              have heq : (⟨(hi (r₁ k ⟨z.1 - N, hz'⟩)).1 - N,
                  by have := (hi (r₁ k ⟨z.1 - N, hz'⟩)).2; omega⟩ : Fin N) =
                  r₁ k ⟨z.1 - N, hz'⟩ := by
                ext; dsimp [hi]; omega
              rw [heq, Equiv.symm_apply_apply]
              ext; dsimp [hi]; omega
          right_inv := fun z => by
            by_cases hz : z.1 < N
            · have hlt : (lo ((r₀ k).symm ⟨z.1, hz⟩)).1 < N := ((r₀ k).symm ⟨z.1, hz⟩).2
              simp only [hz, ↓reduceDIte, hlt]
              ext; simp [lo]
            · simp only [hz, ↓reduceDIte]
              have hz' : z.1 - N < N := by have := z.2; omega
              have hnot : ¬((hi ((r₁ k).symm ⟨z.1 - N, hz'⟩)).1 < N) := by
                dsimp [hi]; omega
              simp only [hnot, ↓reduceDIte]
              have heq : (⟨(hi ((r₁ k).symm ⟨z.1 - N, hz'⟩)).1 - N,
                  by have := (hi ((r₁ k).symm ⟨z.1 - N, hz'⟩)).2; omega⟩ : Fin N) =
                  (r₁ k).symm ⟨z.1 - N, hz'⟩ := by
                ext; dsimp [hi]; omega
              rw [heq, Equiv.apply_symm_apply]
              ext; dsimp [hi]; omega }
      let route : Fin (2 * (d + 1)) → Equiv.Perm (Fin (2 ^ (d + 1))) := fun s =>
        if hs0 : s.1 = 0 then 1
        else if hsend : s.1 = 2 * d + 1 then π
        else (swIn).trans (liftMid ⟨s.1 - 1, by omega⟩)
      refine ⟨route, by simp [route], ?_, fun s hs x => ?_⟩
      · dsimp only [route]
        split_ifs <;> first | omega | rfl
      by_cases hs0 : s = 0
      · subst hs0
        simp only [route, Nat.zero_add, ↓reduceDIte, one_ne_zero, show (1 : ℕ) ≠ 2 * d + 1 by omega,
          Equiv.Perm.one_apply, Equiv.trans_apply,
          show benesBit (d' + 1 + 1) 0 = d from benesBit_succ_zero d]
        have hl0 : liftMid ⟨0, by omega⟩ = 1 := by
          ext z
          change (if hz : z.1 < N then lo (r₀ ⟨0, by omega⟩ ⟨z.1, hz⟩)
            else hi (r₁ ⟨0, by omega⟩ ⟨z.1 - N, by have := z.2; omega⟩)).1 = z.1
          rw [hr₀_0, hr₁_0]
          by_cases hz : z.1 < N
          · simp [hz, lo]
          · simp only [hz, ↓reduceDIte, hi, Equiv.Perm.one_apply]; omega
        rw [hl0, Equiv.Perm.one_apply]
        change (swInFun x).1 = x.1 ∨ (swInFun x).1 = flipBit d x.1
        dsimp only [swInFun]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      · by_cases hlast : s = 2 * d
        · subst hlast
          have hnot0 : 2 * d ≠ 0 := by omega
          have hnot0' : 2 * d + 1 ≠ 0 := by omega
          have hnotend : 2 * d ≠ 2 * d + 1 := by omega
          have hbit_last : benesBit (d' + 1 + 1) (2 * d) = d := benesBit_succ_last hd1
          simp only [route, hnot0, hnot0', hnotend, ↓reduceDIte, Equiv.trans_apply, hbit_last]
          have hsame_proj : proj (π x) = proj (liftMid ⟨2 * d - 1, by omega⟩ (swIn x)) := by
            have hinv : swIn (swIn x) = x := hswIn_invol x
            set y := swIn x
            conv_lhs => rw [← hinv]
            by_cases hy : y.1 < N
            · let a : Fin N := ⟨y.1, hy⟩
              have hy_lo : y = lo a := rfl
              rw [hy_lo, hswIn_lo a, hsel_top a]
              simp only [liftMid, Equiv.coe_fn_mk, lo, a.2, ↓reduceDIte, hr₀_end]
              exact (Fin.ext (Nat.mod_eq_of_lt (π₀ a).2)).symm
            · let a : Fin N := ⟨y.1 - N, by have := y.2; omega⟩
              have hy_hi : y = hi a := Fin.ext (by change y.1 = y.1 - N + N; omega)
              rw [hy_hi, hswIn_hi a]
              change f₁ a = _
              have hnotlt : ¬((hi a).1 < N) := by dsimp [hi]; omega
              simp only [liftMid, Equiv.coe_fn_mk, hnotlt, ↓reduceDIte, hr₁_end]
              have ha' : (⟨(hi a).1 - N, by have := (hi a).2; omega⟩ : Fin N) = a := by
                ext; simp [hi]
              rw [ha']
              change f₁ a = proj (hi (π₁ a))
              have hproj_hi : proj (hi (π₁ a)) = π₁ a := by
                apply Fin.ext; change ((π₁ a).1 + N) % N = (π₁ a).1
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (π₁ a).2]
              rw [hproj_hi]; rfl
          set u := (liftMid ⟨2 * d - 1, by omega⟩ (swIn x))
          have hmod : (π x).1 % N = u.1 % N := congrArg Fin.val hsame_proj
          have h1 : (π x).1 < 2 * N := by rw [← h2N]; exact (π x).2
          have h2 : u.1 < 2 * N := by rw [← h2N]; exact u.2
          rw [flipBit_top u.2]
          have hmod_ge : ∀ z : ℕ, N ≤ z → z < 2 * N → z % N = z - N := fun z hz1 hz2 => by
            have hsub : z = (z - N) + N := by omega
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          by_cases hu : u.1 < N <;> by_cases hpx : (π x).1 < N
          · left; rw [Nat.mod_eq_of_lt hpx, Nat.mod_eq_of_lt hu] at hmod; exact hmod
          · right
            have hdiv := hmod_ge (π x).1 (by omega) h1
            rw [hdiv, Nat.mod_eq_of_lt hu] at hmod
            change (π x).1 = if u.1 < N then u.1 + N else u.1 - N
            simp only [hu, ↓reduceIte]; omega
          · right
            have hdiv := hmod_ge u.1 (by omega) h2
            rw [Nat.mod_eq_of_lt hpx, hdiv] at hmod
            change (π x).1 = if u.1 < N then u.1 + N else u.1 - N
            simp only [hu, ↓reduceIte]; omega
          · left
            have hdiv1 := hmod_ge (π x).1 (by omega) h1
            have hdiv2 := hmod_ge u.1 (by omega) h2
            rw [hdiv1, hdiv2] at hmod; omega
        · have hs_mid : s - 1 + 1 < 2 * d := by omega
          have hs_bit : benesBit (d' + 1 + 1) s = benesBit d (s - 1) := by
            have := benesBit_succ_succ (d := d) (s := s - 1) (by omega)
            rwa [Nat.sub_add_cancel (by omega)] at this
          have h1 : s + 1 ≠ 0 := by omega
          have h2 : s + 1 ≠ 2 * d + 1 := by omega
          have h3 : s ≠ 2 * d + 1 := by omega
          simp only [route, h1, h2, hs0, h3, ↓reduceDIte, Equiv.trans_apply, hs_bit,
            Nat.add_sub_cancel]
          set y := swIn x
          have hidx_eq : (⟨s - 1 + 1, hs_mid⟩ : Fin (2 * d)) = ⟨s, by omega⟩ :=
            Fin.ext (Nat.sub_add_cancel (by omega))
          by_cases hy : y.1 < N
          · simp only [liftMid, Equiv.coe_fn_mk, hy, ↓reduceDIte, lo]
            have hstep := hr₀_step (s - 1) hs_mid ⟨y.1, hy⟩
            rwa [hidx_eq] at hstep
          · simp only [liftMid, Equiv.coe_fn_mk, hy, ↓reduceDIte, hi]
            have hstep := hr₁_step (s - 1) hs_mid ⟨y.1 - N, by have := y.2; omega⟩
            rw [hidx_eq] at hstep
            have hb_lt : benesBit d (s - 1) < d := benesBit_lt hd1
            change (r₁ ⟨s, by omega⟩ ⟨y.1 - N, _⟩).1 + 2 ^ d =
                (r₁ ⟨s - 1, by omega⟩ ⟨y.1 - N, _⟩).1 + 2 ^ d ∨
              (r₁ ⟨s, by omega⟩ ⟨y.1 - N, _⟩).1 + 2 ^ d =
                flipBit (benesBit d (s - 1)) ((r₁ ⟨s - 1, by omega⟩ ⟨y.1 - N, _⟩).1 + 2 ^ d)
            rw [flipBit_add_pow hb_lt]
            rcases hstep with hEq | hFl
            · left; omega
            · right; omega

/-- The **Wrapped Beneš Network** `wBenes d` (`d ≥ 2`): a 4-regular simple graph on
`2 d · 2^d` vertices `s * 2^d + x` (`s < 2 d`, `x < 2^d`). -/
@[expose]
def wBenes (d : ℕ) : Graph where
  vertices := List.range (2 * d * 2 ^ d)
  edges := (List.range (2 * d)).flatMap fun s =>
    let s' := (s + 1) % (2 * d)
    (List.range (2 ^ d)).flatMap fun x =>
      [(s * 2 ^ d + x, s' * 2 ^ d + x),
       (s * 2 ^ d + x, s' * 2 ^ d + flipBit (benesBit d s) x)]

theorem wBenes_def (d : ℕ) :
    wBenes d =
      { vertices := List.range (2 * d * 2 ^ d)
        edges := (List.range (2 * d)).flatMap fun s =>
          let s' := (s + 1) % (2 * d)
          (List.range (2 ^ d)).flatMap fun x =>
            [(s * 2 ^ d + x, s' * 2 ^ d + x),
             (s * 2 ^ d + x, s' * 2 ^ d + flipBit (benesBit d s) x)] } := rfl

/-- Explicit list of the 4 neighbors of vertex `u` in `wBenes d`. -/
@[expose]
def wBenesNbr (d u : ℕ) : Fin 4 → ℕ :=
  let N := 2 ^ d
  let s := u / N
  let x := u % N
  let sf := (s + 1) % (2 * d)
  let sb := (s + 2 * d - 1) % (2 * d)
  fun i => match i with
    | ⟨0, _⟩ => sf * N + x
    | ⟨1, _⟩ => sf * N + flipBit (benesBit d s) x
    | ⟨2, _⟩ => sb * N + x
    | ⟨3, _⟩ => sb * N + flipBit (benesBit d sb) x

theorem wBenesNbr_def (d u : ℕ) :
    wBenesNbr d u = (
      let N := 2 ^ d
      let s := u / N
      let x := u % N
      let sf := (s + 1) % (2 * d)
      let sb := (s + 2 * d - 1) % (2 * d)
      fun i => match i with
        | ⟨0, _⟩ => sf * N + x
        | ⟨1, _⟩ => sf * N + flipBit (benesBit d s) x
        | ⟨2, _⟩ => sb * N + x
        | ⟨3, _⟩ => sb * N + flipBit (benesBit d sb) x) := rfl

theorem wBenes_adj_iff {d : ℕ} (hd : 2 ≤ d) {u v : ℕ} :
    (wBenes d).toSimpleGraph.Adj u v ↔
      u < 2 * d * 2 ^ d ∧ v < 2 * d * 2 ^ d ∧
      ∃ i : Fin 4, wBenesNbr d u i = v := by
  have hN : 0 < 2 ^ d := Nat.two_pow_pos d
  have h2d : 4 ≤ 2 * d := by omega
  have hadj_raw : (wBenes d).toSimpleGraph.Adj u v ↔
      u ≠ v ∧
      ((∃ s < 2 * d, ∃ x < 2 ^ d,
          u = s * 2 ^ d + x ∧
          (v = ((s + 1) % (2 * d)) * 2 ^ d + x ∨
           v = ((s + 1) % (2 * d)) * 2 ^ d + flipBit (benesBit d s) x)) ∨
       (∃ s < 2 * d, ∃ x < 2 ^ d,
          v = s * 2 ^ d + x ∧
          (u = ((s + 1) % (2 * d)) * 2 ^ d + x ∨
           u = ((s + 1) % (2 * d)) * 2 ^ d + flipBit (benesBit d s) x))) := by
    unfold wBenes Graph.toSimpleGraph
    simp only [SimpleGraph.fromRel_adj, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, ⟨s, hs, x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨s, hs, x, hx, ⟨rfl, rfl⟩ | ⟨rfl,
      rfl⟩⟩⟩
      · exact ⟨hne, Or.inl ⟨s, hs, x, hx, rfl, Or.inl rfl⟩⟩
      · exact ⟨hne, Or.inl ⟨s, hs, x, hx, rfl, Or.inr rfl⟩⟩
      · exact ⟨hne, Or.inr ⟨s, hs, x, hx, rfl, Or.inl rfl⟩⟩
      · exact ⟨hne, Or.inr ⟨s, hs, x, hx, rfl, Or.inr rfl⟩⟩
    · rintro ⟨hne, ⟨s, hs, x, hx, rfl, rfl | rfl⟩ | ⟨s, hs, x, hx, rfl, rfl | rfl⟩⟩
      · exact ⟨hne, Or.inl ⟨s, hs, x, hx, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨hne, Or.inl ⟨s, hs, x, hx, Or.inr ⟨rfl, rfl⟩⟩⟩
      · exact ⟨hne, Or.inr ⟨s, hs, x, hx, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨hne, Or.inr ⟨s, hs, x, hx, Or.inr ⟨rfl, rfl⟩⟩⟩
  rw [hadj_raw]
  constructor
  · rintro ⟨_, ⟨s, hs, x, hx, rfl, rfl | rfl⟩ | ⟨s, hs, x, hx, rfl, rfl | rfl⟩⟩
    · have hdiv : (s * 2 ^ d + x) / 2 ^ d = s := mul_add_div_eq hx
      have hmod : (s * 2 ^ d + x) % 2 ^ d = x := mul_add_mod_eq hx
      have hsf : (s + 1) % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
      refine ⟨by nlinarith, by nlinarith, ⟨0, by decide⟩, ?_⟩
      simp [wBenesNbr, hdiv, hmod]
    · have hdiv : (s * 2 ^ d + x) / 2 ^ d = s := mul_add_div_eq hx
      have hmod : (s * 2 ^ d + x) % 2 ^ d = x := mul_add_mod_eq hx
      have hsf : (s + 1) % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
      have hfl : flipBit (benesBit d s) x < 2 ^ d := flipBit_lt (benesBit_lt (by omega)) hx
      refine ⟨by nlinarith, by nlinarith, ⟨1, by decide⟩, ?_⟩
      simp [wBenesNbr, hdiv, hmod]
    · have hsf : (s + 1) % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
      have hdiv : (((s + 1) % (2 * d)) * 2 ^ d + x) / 2 ^ d = (s + 1) % (2 * d) :=
        mul_add_div_eq hx
      have hmod : (((s + 1) % (2 * d)) * 2 ^ d + x) % 2 ^ d = x := mul_add_mod_eq hx
      have hsb : ((s + 1) % (2 * d) + 2 * d - 1) % (2 * d) = s :=
        succ_mod_pred_mod (by omega) hs
      refine ⟨by nlinarith, by nlinarith, ⟨2, by decide⟩, ?_⟩
      simp [wBenesNbr, hdiv, hmod, hsb]
    · have hsf : (s + 1) % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
      have hfl : flipBit (benesBit d s) x < 2 ^ d := flipBit_lt (benesBit_lt (by omega)) hx
      have hdiv : (((s + 1) % (2 * d)) * 2 ^ d + flipBit (benesBit d s) x) / 2 ^ d =
          (s + 1) % (2 * d) := mul_add_div_eq hfl
      have hmod : (((s + 1) % (2 * d)) * 2 ^ d + flipBit (benesBit d s) x) % 2 ^ d =
          flipBit (benesBit d s) x := mul_add_mod_eq hfl
      have hsb : ((s + 1) % (2 * d) + 2 * d - 1) % (2 * d) = s :=
        succ_mod_pred_mod (by omega) hs
      refine ⟨by nlinarith, by nlinarith, ⟨3, by decide⟩, ?_⟩
      simp [wBenesNbr, hdiv, hmod, hsb, flipBit_invol]
  · rintro ⟨hu, hv, i, rfl⟩
    set s := u / 2 ^ d
    set x := u % 2 ^ d
    have hs : s < 2 * d := (Nat.div_lt_iff_lt_mul hN).mpr hu
    have hx : x < 2 ^ d := Nat.mod_lt u hN
    have hu_eq : u = s * 2 ^ d + x := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod u (2 ^ d)).symm
    have hsf_ne : (s + 1) % (2 * d) ≠ s := by
      by_cases hlast : s + 1 = 2 * d
      · rw [hlast, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hsb_lt : (s + 2 * d - 1) % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
    have hsb_succ : ((s + 2 * d - 1) % (2 * d) + 1) % (2 * d) = s :=
      pred_mod_succ_mod (by omega) hs
    have hsb_ne : (s + 2 * d - 1) % (2 * d) ≠ s := by
      intro heq; rw [heq] at hsb_succ; exact hsf_ne hsb_succ
    fin_cases i
    · refine ⟨?_, Or.inl ⟨s, hs, x, hx, hu_eq, Or.inl rfl⟩⟩
      intro heq
      have hdiv := congrArg (· / 2 ^ d) heq
      change s = ((s + 1) % (2 * d) * 2 ^ d + x) / 2 ^ d at hdiv
      rw [mul_add_div_eq hx] at hdiv
      exact hsf_ne hdiv.symm
    · have hfl : flipBit (benesBit d s) x < 2 ^ d := flipBit_lt (benesBit_lt (by omega)) hx
      refine ⟨?_, Or.inl ⟨s, hs, x, hx, hu_eq, Or.inr rfl⟩⟩
      intro heq
      have hdiv := congrArg (· / 2 ^ d) heq
      change s = ((s + 1) % (2 * d) * 2 ^ d + flipBit (benesBit d s) x) / 2 ^ d at hdiv
      rw [mul_add_div_eq hfl] at hdiv
      exact hsf_ne hdiv.symm
    · refine ⟨?_, Or.inr ⟨(s + 2 * d - 1) % (2 * d), hsb_lt, x, hx, rfl, Or.inl ?_⟩⟩
      · intro heq
        have hdiv := congrArg (· / 2 ^ d) heq
        change s = ((s + 2 * d - 1) % (2 * d) * 2 ^ d + x) / 2 ^ d at hdiv
        rw [mul_add_div_eq hx] at hdiv
        exact hsb_ne hdiv.symm
      · rw [hsb_succ]; exact hu_eq
    · set sb := (s + 2 * d - 1) % (2 * d)
      have hfl : flipBit (benesBit d sb) x < 2 ^ d := flipBit_lt (benesBit_lt (by omega)) hx
      refine ⟨?_, Or.inr ⟨sb, hsb_lt, flipBit (benesBit d sb) x, hfl, rfl, Or.inr ?_⟩⟩
      · intro heq
        have hdiv := congrArg (· / 2 ^ d) heq
        change s = (sb * 2 ^ d + flipBit (benesBit d sb) x) / 2 ^ d at hdiv
        rw [mul_add_div_eq hfl] at hdiv
        exact hsb_ne hdiv.symm
      · rw [hsb_succ, flipBit_invol]; exact hu_eq

theorem wBenesNbr_inj {d u : ℕ} (hd : 2 ≤ d) (hu : u < 2 * d * 2 ^ d) :
    Function.Injective (wBenesNbr d u) := by
  have hN : 0 < 2 ^ d := Nat.two_pow_pos d
  set s := u / 2 ^ d
  set x := u % 2 ^ d
  have hs : s < 2 * d := (Nat.div_lt_iff_lt_mul hN).mpr hu
  have hx : x < 2 ^ d := Nat.mod_lt u hN
  have hsf_ne_sb : (s + 1) % (2 * d) ≠ (s + 2 * d - 1) % (2 * d) := by
    by_cases hs0 : s = 0
    · rw [hs0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * d),
        Nat.mod_eq_of_lt (by omega : 2 * d - 1 < 2 * d)]; omega
    · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      have hsub : s + 2 * d - 1 = (s - 1) + 2 * d := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : s - 1 < 2 * d)]
      by_cases hlast : s + 1 = 2 * d
      · rw [hlast, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega : s + 1 < 2 * d)]; omega
  have hfl1 : flipBit (benesBit d s) x < 2 ^ d := flipBit_lt (benesBit_lt (by omega)) hx
  have hfl2 : flipBit (benesBit d ((s + 2 * d - 1) % (2 * d))) x < 2 ^ d :=
    flipBit_lt (benesBit_lt (by omega)) hx
  have hx' : u % 2 ^ d < 2 ^ d := hx
  have hfl1' : flipBit (benesBit d (u / 2 ^ d)) (u % 2 ^ d) < 2 ^ d := hfl1
  have hfl2' : flipBit (benesBit d ((u / 2 ^ d + 2 * d - 1) % (2 * d))) (u % 2 ^ d) < 2 ^ d := hfl2
  intro i j hEq
  have hdiv := congrArg (· / 2 ^ d) hEq
  have hmod := congrArg (· % 2 ^ d) hEq
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    dsimp only [wBenesNbr] at hdiv hmod
    simp only [mul_add_div_eq hx', mul_add_div_eq hfl1', mul_add_div_eq hfl2'] at hdiv
    simp only [mul_add_mod_eq hx', mul_add_mod_eq hfl1', mul_add_mod_eq hfl2'] at hmod
  · exact absurd hmod.symm (flipBit_ne _ _)
  · exact absurd hdiv hsf_ne_sb
  · exact absurd hdiv hsf_ne_sb
  · exact absurd hmod (flipBit_ne _ _)
  · exact absurd hdiv hsf_ne_sb
  · exact absurd hdiv hsf_ne_sb
  · exact absurd hdiv.symm hsf_ne_sb
  · exact absurd hdiv.symm hsf_ne_sb
  · exact absurd hmod.symm (flipBit_ne _ _)
  · exact absurd hdiv.symm hsf_ne_sb
  · exact absurd hdiv.symm hsf_ne_sb
  · exact absurd hmod (flipBit_ne _ _)

theorem wBenes_degree {d : ℕ} (hd : 2 ≤ d) (v : {u // u ∈ (wBenes d).vertices}) :
    (wBenes d).induced.degree v = 4 := by
  classical
  have hv : v.1 < 2 * d * 2 ^ d := List.mem_range.mp v.2
  have hN : 0 < 2 ^ d := Nat.two_pow_pos d
  have hnbr_lt : ∀ i : Fin 4, wBenesNbr d v.1 i < 2 * d * 2 ^ d := fun i => by
    have hs : v.1 / 2 ^ d < 2 * d := (Nat.div_lt_iff_lt_mul hN).mpr hv
    have hx : v.1 % 2 ^ d < 2 ^ d := Nat.mod_lt v.1 hN
    have hsf : (v.1 / 2 ^ d + 1) % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
    have hsb : (v.1 / 2 ^ d + 2 * d - 1) % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
    have hfl1 : flipBit (benesBit d (v.1 / 2 ^ d)) (v.1 % 2 ^ d) < 2 ^ d :=
      flipBit_lt (benesBit_lt (by omega)) hx
    have hfl2 : flipBit (benesBit d ((v.1 / 2 ^ d + 2 * d - 1) % (2 * d))) (v.1 % 2 ^ d) <
        2 ^ d := flipBit_lt (benesBit_lt (by omega)) hx
    fin_cases i <;> dsimp only [wBenesNbr] <;> nlinarith
  rw [SimpleGraph.degree, ← Fintype.card_fin 4]
  symm
  refine Finset.card_bij
    (fun i _ => (⟨wBenesNbr d v.1 i, List.mem_range.mpr (hnbr_lt i)⟩ :
      {u // u ∈ (wBenes d).vertices}))
    (fun i _ => ?_)
    (fun i _ j _ hEq => wBenesNbr_inj hd hv (congrArg Subtype.val hEq))
    (fun w hw => ?_)
  · rw [SimpleGraph.mem_neighborFinset]
    exact (wBenes_adj_iff hd).mpr ⟨hv, hnbr_lt i, i, rfl⟩
  · rw [SimpleGraph.mem_neighborFinset] at hw
    obtain ⟨_, _, i, hi⟩ := (wBenes_adj_iff hd).mp hw
    exact ⟨i, Finset.mem_univ i, Subtype.ext hi⟩

end WrappedBenes

/-! ### 3. Split Wrapped Beneš Graph `cbBenes` (3-Regular Bipartite) -/

section SplitWrappedBenes

/-- The **Split Wrapped Beneš Graph** `cbBenes d` (`d ≥ 2`): a 3-regular bipartite simple graph
on `4 d · 2^d` vertices `t * 2^d + x` (`t < 4 d`, `x < 2^d`). -/
@[expose]
def cbBenes (d : ℕ) : Graph where
  vertices := List.range (4 * d * 2 ^ d)
  edges := (List.range (2 * d)).flatMap fun s =>
    let s' := (s + 1) % (2 * d)
    (List.range (2 ^ d)).flatMap fun x =>
      [((2 * s) * 2 ^ d + x, (2 * s + 1) * 2 ^ d + x),
       ((2 * s + 1) * 2 ^ d + x, (2 * s') * 2 ^ d + x),
       ((2 * s + 1) * 2 ^ d + x, (2 * s') * 2 ^ d + flipBit (benesBit d s) x)]

theorem cbBenes_def (d : ℕ) :
    cbBenes d =
      { vertices := List.range (4 * d * 2 ^ d)
        edges := (List.range (2 * d)).flatMap fun s =>
          let s' := (s + 1) % (2 * d)
          (List.range (2 ^ d)).flatMap fun x =>
            [((2 * s) * 2 ^ d + x, (2 * s + 1) * 2 ^ d + x),
             ((2 * s + 1) * 2 ^ d + x, (2 * s') * 2 ^ d + x),
             ((2 * s + 1) * 2 ^ d + x, (2 * s') * 2 ^ d + flipBit (benesBit d s) x)] } := rfl

/-- Explicit 2-colouring showing `cbBenes d` is bipartite. -/
def cbBenesBipart (d u : ℕ) : Bool := (u / 2 ^ d) % 2 == 0

/-- Explicit list of the 3 neighbors of vertex `u` in `cbBenes d`. -/
@[expose]
def cbBenesNbr (d u : ℕ) : Fin 3 → ℕ :=
  let N := 2 ^ d
  let t := u / N
  let x := u % N
  let s := t / 2
  if t % 2 = 0 then
    let sb := (s + 2 * d - 1) % (2 * d)
    fun i => match i with
      | ⟨0, _⟩ => (2 * s + 1) * N + x
      | ⟨1, _⟩ => (2 * sb + 1) * N + x
      | ⟨2, _⟩ => (2 * sb + 1) * N + flipBit (benesBit d sb) x
  else
    let sf := (s + 1) % (2 * d)
    fun i => match i with
      | ⟨0, _⟩ => (2 * s) * N + x
      | ⟨1, _⟩ => (2 * sf) * N + x
      | ⟨2, _⟩ => (2 * sf) * N + flipBit (benesBit d s) x

theorem cbBenesNbr_def (d u : ℕ) :
    cbBenesNbr d u = (
      let N := 2 ^ d
      let t := u / N
      let x := u % N
      let s := t / 2
      if t % 2 = 0 then
        let sb := (s + 2 * d - 1) % (2 * d)
        fun i => match i with
          | ⟨0, _⟩ => (2 * s + 1) * N + x
          | ⟨1, _⟩ => (2 * sb + 1) * N + x
          | ⟨2, _⟩ => (2 * sb + 1) * N + flipBit (benesBit d sb) x
      else
        let sf := (s + 1) % (2 * d)
        fun i => match i with
          | ⟨0, _⟩ => (2 * s) * N + x
          | ⟨1, _⟩ => (2 * sf) * N + x
          | ⟨2, _⟩ => (2 * sf) * N + flipBit (benesBit d s) x) := rfl

theorem cbBenes_bipartite {d : ℕ} (hd : 2 ≤ d) {u v : ℕ}
    (hadj : (cbBenes d).toSimpleGraph.Adj u v) :
    cbBenesBipart d u ≠ cbBenesBipart d v := by
  unfold cbBenes Graph.toSimpleGraph at hadj
  simp only [SimpleGraph.fromRel_adj, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq] at hadj
  rcases hadj with ⟨_, ⟨s, hs, x, hx, h⟩ | ⟨s, hs, x, hx, h⟩⟩
  all_goals
    have hfl : flipBit (benesBit d s) x < 2 ^ d := flipBit_lt (benesBit_lt (by omega)) hx
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      simp [cbBenesBipart, mul_add_div_eq hx, mul_add_div_eq hfl]

theorem cbBenes_adj_iff {d : ℕ} (hd : 2 ≤ d) {u v : ℕ} :
    (cbBenes d).toSimpleGraph.Adj u v ↔
      u < 4 * d * 2 ^ d ∧ v < 4 * d * 2 ^ d ∧
      ∃ i : Fin 3, cbBenesNbr d u i = v := by
  have hN : 0 < 2 ^ d := Nat.two_pow_pos d
  have h2d : 4 ≤ 2 * d := by omega
  have hadj_raw : (cbBenes d).toSimpleGraph.Adj u v ↔
      u ≠ v ∧
      ((∃ s < 2 * d, ∃ x < 2 ^ d,
          (u = (2 * s) * 2 ^ d + x ∧ v = (2 * s + 1) * 2 ^ d + x) ∨
          (u = (2 * s + 1) * 2 ^ d + x ∧
            (v = (2 * ((s + 1) % (2 * d))) * 2 ^ d + x ∨
             v = (2 * ((s + 1) % (2 * d))) * 2 ^ d + flipBit (benesBit d s) x))) ∨
       (∃ s < 2 * d, ∃ x < 2 ^ d,
          (v = (2 * s) * 2 ^ d + x ∧ u = (2 * s + 1) * 2 ^ d + x) ∨
          (v = (2 * s + 1) * 2 ^ d + x ∧
            (u = (2 * ((s + 1) % (2 * d))) * 2 ^ d + x ∨
             u = (2 * ((s + 1) % (2 * d))) * 2 ^ d + flipBit (benesBit d s) x)))) := by
    unfold cbBenes Graph.toSimpleGraph
    simp only [SimpleGraph.fromRel_adj, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, ⟨s, hs, x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨s, hs, x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
      · exact ⟨hne, Or.inl ⟨s, hs, x, hx, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨hne, Or.inl ⟨s, hs, x, hx, Or.inr ⟨rfl, Or.inl rfl⟩⟩⟩
      · exact ⟨hne, Or.inl ⟨s, hs, x, hx, Or.inr ⟨rfl, Or.inr rfl⟩⟩⟩
      · exact ⟨hne, Or.inr ⟨s, hs, x, hx, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨hne, Or.inr ⟨s, hs, x, hx, Or.inr ⟨rfl, Or.inl rfl⟩⟩⟩
      · exact ⟨hne, Or.inr ⟨s, hs, x, hx, Or.inr ⟨rfl, Or.inr rfl⟩⟩⟩
    · rintro ⟨hne, ⟨s, hs, x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩⟩ |
          ⟨s, hs, x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩⟩⟩
      · exact ⟨hne, Or.inl ⟨s, hs, x, hx, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨hne, Or.inl ⟨s, hs, x, hx, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
      · exact ⟨hne, Or.inl ⟨s, hs, x, hx, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩
      · exact ⟨hne, Or.inr ⟨s, hs, x, hx, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨hne, Or.inr ⟨s, hs, x, hx, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
      · exact ⟨hne, Or.inr ⟨s, hs, x, hx, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩
  rw [hadj_raw]
  constructor
  · rintro ⟨_, ⟨s, hs, x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩⟩ |
        ⟨s, hs, x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩⟩⟩
    · have hdiv : ((2 * s) * 2 ^ d + x) / 2 ^ d = 2 * s := mul_add_div_eq hx
      have hmod : ((2 * s) * 2 ^ d + x) % 2 ^ d = x := mul_add_mod_eq hx
      refine ⟨by nlinarith, by nlinarith, ⟨0, by decide⟩, ?_⟩
      simp [cbBenesNbr, hdiv, hmod]
    · have hsf : (s + 1) % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
      have hdiv : ((2 * s + 1) * 2 ^ d + x) / 2 ^ d = 2 * s + 1 := mul_add_div_eq hx
      have hmod : ((2 * s + 1) * 2 ^ d + x) % 2 ^ d = x := mul_add_mod_eq hx
      refine ⟨by nlinarith, by nlinarith, ⟨1, by decide⟩, ?_⟩
      simp [cbBenesNbr, hdiv, hmod, show (2 * s + 1) / 2 = s by omega]
    · have hsf : (s + 1) % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
      have hfl : flipBit (benesBit d s) x < 2 ^ d := flipBit_lt (benesBit_lt (by omega)) hx
      have hdiv : ((2 * s + 1) * 2 ^ d + x) / 2 ^ d = 2 * s + 1 := mul_add_div_eq hx
      have hmod : ((2 * s + 1) * 2 ^ d + x) % 2 ^ d = x := mul_add_mod_eq hx
      refine ⟨by nlinarith, by nlinarith, ⟨2, by decide⟩, ?_⟩
      simp [cbBenesNbr, hdiv, hmod, show (2 * s + 1) / 2 = s by omega]
    · have hdiv : ((2 * s + 1) * 2 ^ d + x) / 2 ^ d = 2 * s + 1 := mul_add_div_eq hx
      have hmod : ((2 * s + 1) * 2 ^ d + x) % 2 ^ d = x := mul_add_mod_eq hx
      refine ⟨by nlinarith, by nlinarith, ⟨0, by decide⟩, ?_⟩
      simp [cbBenesNbr, hdiv, hmod, show (2 * s + 1) / 2 = s by omega]
    · have hsf : (s + 1) % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
      have hdiv : ((2 * ((s + 1) % (2 * d))) * 2 ^ d + x) / 2 ^ d =
          2 * ((s + 1) % (2 * d)) := mul_add_div_eq hx
      have hmod : ((2 * ((s + 1) % (2 * d))) * 2 ^ d + x) % 2 ^ d = x := mul_add_mod_eq hx
      have hsb : ((s + 1) % (2 * d) + 2 * d - 1) % (2 * d) = s :=
        succ_mod_pred_mod (by omega) hs
      refine ⟨by nlinarith, by nlinarith, ⟨1, by decide⟩, ?_⟩
      simp [cbBenesNbr, hdiv, hmod, hsb]
    · have hsf : (s + 1) % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
      have hfl : flipBit (benesBit d s) x < 2 ^ d := flipBit_lt (benesBit_lt (by omega)) hx
      have hdiv : ((2 * ((s + 1) % (2 * d))) * 2 ^ d + flipBit (benesBit d s) x) / 2 ^ d =
          2 * ((s + 1) % (2 * d)) := mul_add_div_eq hfl
      have hmod : ((2 * ((s + 1) % (2 * d))) * 2 ^ d + flipBit (benesBit d s) x) % 2 ^ d =
          flipBit (benesBit d s) x := mul_add_mod_eq hfl
      have hsb : ((s + 1) % (2 * d) + 2 * d - 1) % (2 * d) = s :=
        succ_mod_pred_mod (by omega) hs
      refine ⟨by nlinarith, by nlinarith, ⟨2, by decide⟩, ?_⟩
      simp [cbBenesNbr, hdiv, hmod, hsb, flipBit_invol]
  · rintro ⟨hu, hv, i, rfl⟩
    set t := u / 2 ^ d
    set x := u % 2 ^ d
    set s := t / 2
    have ht : t < 4 * d := (Nat.div_lt_iff_lt_mul hN).mpr hu
    have hs : s < 2 * d := by omega
    have hx : x < 2 ^ d := Nat.mod_lt u hN
    have hu_eq : u = t * 2 ^ d + x := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod u (2 ^ d)).symm
    by_cases hpar : u / 2 ^ d % 2 = 0
    · have ht_eq : t = 2 * s := by omega
      have hsb_lt : (s + 2 * d - 1) % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
      have hsb_succ : ((s + 2 * d - 1) % (2 * d) + 1) % (2 * d) = s :=
        pred_mod_succ_mod (by omega) hs
      have hne_par : ∀ k y, y < 2 ^ d → u ≠ (2 * k + 1) * 2 ^ d + y := fun k y hy heq => by
        have hdiv := congrArg (· / 2 ^ d) heq
        rw [mul_add_div_eq hy] at hdiv
        omega
      fin_cases i
      · simp only [cbBenesNbr, hpar, ↓reduceIte]
        refine ⟨hne_par s x hx, Or.inl ⟨s, hs, x, hx, Or.inl ⟨by rw [hu_eq, ht_eq], rfl⟩⟩⟩
      · simp only [cbBenesNbr, hpar, ↓reduceIte]
        refine ⟨hne_par _ x hx, Or.inr ⟨(s + 2 * d - 1) % (2 * d), hsb_lt, x, hx,
          Or.inr ⟨rfl, Or.inl ?_⟩⟩⟩
        rw [hsb_succ, ← ht_eq]; exact hu_eq
      · set sb := (s + 2 * d - 1) % (2 * d)
        have hfl : flipBit (benesBit d sb) x < 2 ^ d := flipBit_lt (benesBit_lt (by omega)) hx
        simp only [cbBenesNbr, hpar, ↓reduceIte]
        refine ⟨hne_par sb _ hfl, Or.inr ⟨sb, hsb_lt, flipBit (benesBit d sb) x, hfl,
          Or.inr ⟨rfl, Or.inr ?_⟩⟩⟩
        rw [hsb_succ, flipBit_invol, ← ht_eq]; exact hu_eq
    · have ht_eq : t = 2 * s + 1 := by omega
      have hne_par : ∀ k y, y < 2 ^ d → u ≠ (2 * k) * 2 ^ d + y := fun k y hy heq => by
        have hdiv := congrArg (· / 2 ^ d) heq
        rw [mul_add_div_eq hy] at hdiv
        omega
      fin_cases i
      · simp only [cbBenesNbr, hpar, ↓reduceIte]
        refine ⟨hne_par s x hx, Or.inr ⟨s, hs, x, hx, Or.inl ⟨rfl, by rw [hu_eq, ht_eq]⟩⟩⟩
      · simp only [cbBenesNbr, hpar, ↓reduceIte]
        refine ⟨hne_par _ x hx, Or.inl ⟨s, hs, x, hx,
          Or.inr ⟨by rw [hu_eq, ht_eq], Or.inl rfl⟩⟩⟩
      · have hfl : flipBit (benesBit d s) x < 2 ^ d := flipBit_lt (benesBit_lt (by omega)) hx
        simp only [cbBenesNbr, hpar, ↓reduceIte]
        refine ⟨hne_par _ _ hfl, Or.inl ⟨s, hs, x, hx,
          Or.inr ⟨by rw [hu_eq, ht_eq], Or.inr rfl⟩⟩⟩

theorem cbBenesNbr_inj {d u : ℕ} (hd : 2 ≤ d) (hu : u < 4 * d * 2 ^ d) :
    Function.Injective (cbBenesNbr d u) := by
  have hN : 0 < 2 ^ d := Nat.two_pow_pos d
  set t := u / 2 ^ d
  set x := u % 2 ^ d
  set s := t / 2
  have ht : t < 4 * d := (Nat.div_lt_iff_lt_mul hN).mpr hu
  have hs : s < 2 * d := by omega
  have hx : x < 2 ^ d := Nat.mod_lt u hN
  have hsf_ne : (s + 1) % (2 * d) ≠ s := by
    by_cases hlast : s + 1 = 2 * d
    · rw [hlast, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hsb_ne : (s + 2 * d - 1) % (2 * d) ≠ s := by
    by_cases hs0 : s = 0
    · rw [hs0, zero_add, Nat.mod_eq_of_lt (by omega : 2 * d - 1 < 2 * d)]; omega
    · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      have hsub : s + 2 * d - 1 = (s - 1) + 2 * d := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : s - 1 < 2 * d)]; omega
  have hfl1 : flipBit (benesBit d s) x < 2 ^ d := flipBit_lt (benesBit_lt (by omega)) hx
  have hfl2 : flipBit (benesBit d ((s + 2 * d - 1) % (2 * d))) x < 2 ^ d :=
    flipBit_lt (benesBit_lt (by omega)) hx
  have hx' : u % 2 ^ d < 2 ^ d := hx
  have hfl1' : flipBit (benesBit d (u / 2 ^ d / 2)) (u % 2 ^ d) < 2 ^ d := hfl1
  have hfl2' : flipBit (benesBit d ((u / 2 ^ d / 2 + 2 * d - 1) % (2 * d))) (u % 2 ^ d) < 2 ^ d :=
    hfl2
  dsimp only [s] at hsb_ne hsf_ne
  intro i j hEq
  have hdiv := congrArg (· / 2 ^ d) hEq
  have hmod := congrArg (· % 2 ^ d) hEq
  by_cases hpar : u / 2 ^ d % 2 = 0
  · fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      dsimp only at hdiv hmod
      simp only [cbBenesNbr, hpar, ↓reduceIte] at hdiv hmod
      simp only [mul_add_div_eq hx', mul_add_div_eq hfl2'] at hdiv
      simp only [mul_add_mod_eq hx', mul_add_mod_eq hfl2'] at hmod
    · exact absurd (by omega : (u / 2 ^ d / 2 + 2 * d - 1) % (2 * d) = u / 2 ^ d / 2) hsb_ne
    · exact absurd (by omega : (u / 2 ^ d / 2 + 2 * d - 1) % (2 * d) = u / 2 ^ d / 2) hsb_ne
    · exact absurd (by omega : (u / 2 ^ d / 2 + 2 * d - 1) % (2 * d) = u / 2 ^ d / 2) hsb_ne
    · exact absurd hmod.symm (flipBit_ne _ _)
    · exact absurd (by omega : (u / 2 ^ d / 2 + 2 * d - 1) % (2 * d) = u / 2 ^ d / 2) hsb_ne
    · exact absurd hmod (flipBit_ne _ _)
  · fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      dsimp only at hdiv hmod
      simp only [cbBenesNbr, hpar, ↓reduceIte] at hdiv hmod
      simp only [mul_add_div_eq hx', mul_add_div_eq hfl1'] at hdiv
      simp only [mul_add_mod_eq hx', mul_add_mod_eq hfl1'] at hmod
    · exact absurd (by omega : (u / 2 ^ d / 2 + 1) % (2 * d) = u / 2 ^ d / 2) hsf_ne
    · exact absurd (by omega : (u / 2 ^ d / 2 + 1) % (2 * d) = u / 2 ^ d / 2) hsf_ne
    · exact absurd (by omega : (u / 2 ^ d / 2 + 1) % (2 * d) = u / 2 ^ d / 2) hsf_ne
    · exact absurd hmod.symm (flipBit_ne _ _)
    · exact absurd (by omega : (u / 2 ^ d / 2 + 1) % (2 * d) = u / 2 ^ d / 2) hsf_ne
    · exact absurd hmod (flipBit_ne _ _)

theorem cbBenes_degree {d : ℕ} (hd : 2 ≤ d) (v : {u // u ∈ (cbBenes d).vertices}) :
    (cbBenes d).induced.degree v = 3 := by
  classical
  have hv : v.1 < 4 * d * 2 ^ d := List.mem_range.mp v.2
  have hN : 0 < 2 ^ d := Nat.two_pow_pos d
  have hnbr_lt : ∀ i : Fin 3, cbBenesNbr d v.1 i < 4 * d * 2 ^ d := fun i => by
    have ht : v.1 / 2 ^ d < 4 * d := (Nat.div_lt_iff_lt_mul hN).mpr hv
    have hs : v.1 / 2 ^ d / 2 < 2 * d := by omega
    have hx : v.1 % 2 ^ d < 2 ^ d := Nat.mod_lt v.1 hN
    have hsf : (v.1 / 2 ^ d / 2 + 1) % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
    have hsb : (v.1 / 2 ^ d / 2 + 2 * d - 1) % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
    have hfl1 : flipBit (benesBit d (v.1 / 2 ^ d / 2)) (v.1 % 2 ^ d) < 2 ^ d :=
      flipBit_lt (benesBit_lt (by omega)) hx
    have hfl2 : flipBit (benesBit d ((v.1 / 2 ^ d / 2 + 2 * d - 1) % (2 * d))) (v.1 % 2 ^ d) <
        2 ^ d := flipBit_lt (benesBit_lt (by omega)) hx
    by_cases hpar : v.1 / 2 ^ d % 2 = 0 <;> fin_cases i <;>
      simp only [cbBenesNbr, hpar, ↓reduceIte] <;> nlinarith
  rw [SimpleGraph.degree, ← Fintype.card_fin 3]
  symm
  refine Finset.card_bij
    (fun i _ => (⟨cbBenesNbr d v.1 i, List.mem_range.mpr (hnbr_lt i)⟩ :
      {u // u ∈ (cbBenes d).vertices}))
    (fun i _ => ?_)
    (fun i _ j _ hEq => cbBenesNbr_inj hd hv (congrArg Subtype.val hEq))
    (fun w hw => ?_)
  · rw [SimpleGraph.mem_neighborFinset]
    exact (cbBenes_adj_iff hd).mpr ⟨hv, hnbr_lt i, i, rfl⟩
  · rw [SimpleGraph.mem_neighborFinset] at hw
    obtain ⟨_, _, i, hi⟩ := (cbBenes_adj_iff hd).mp hw
    exact ⟨i, Finset.mem_univ i, Subtype.ext hi⟩

end SplitWrappedBenes


end Papers.arxiv_2301_01696
