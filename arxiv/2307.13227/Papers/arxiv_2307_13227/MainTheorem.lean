

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Hiroto Sekido, Kiyoto Yoshino,
   "Regular graphs to induce even periodic Grover walks", arXiv:2307.13227,
   https://arxiv.org/abs/2307.13227. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13227.Preliminaries

import Papers.arxiv_2307_13227.CyclotomicLemmas

/-!
# Main Classification Theorem for Even-Periodic Regular Grover Walks (arXiv:2307.13227)

Formalizes Section 4 (the proof of the main classification theorem) and Section 5 (the open
question for cubic graphs) of Kubota, Sekido, and Yoshino (*Regular graphs to induce even periodic
Grover walks*, arXiv:2307.13227, `main.tex`).

For a finite connected $k$-regular graph $G$ with minimal Grover period $2l$ ($l$ odd, $l \ge 3$),
the eigenvalues of the symmetric normalized adjacency matrix $T(G)$ decompose over the real parts of
cyclotomic Galois cosine orbits indexed by divisors $d \mid 2l$. Splitting the boundary divisors
$d' = l$ and $2d' = 2l$ (whose orbits are singletons $\{-1\}$ and $\{1\}$) cleanly from
$d' \in l.\mathrm{divisors.erase}\ l$ yields the exact vertex-count identity, the exact
second-moment identity, and an integer orbit-balance equation whose RHS is strictly negative.
Comparing this against the smallest-prime-factor threshold `2 + 2 / (l.minFac - 2) ≤ k` proves that
either $G \simeq C_{2l}$ or $(k = 3 \land 3 \mid l)$.

## Main declarations

- `SimpleGraph.card_two_mul_eq_sum_totient_orbit`: exact orbit-multiplicity formula for
  `2 * Fintype.card V`.
- `SimpleGraph.four_mul_trace_symNormAdjMatrix_sq_eq`: exact Möbius–totient formula for
  `4 * (G.symNormAdjMatrix ^ 2).trace`.
- `SimpleGraph.sum_orbit_balance_of_regular_of_isGroverPeriodicWith_two_mul`: integer orbit-balance
  equation substituting the handshaking identity `k * tr(T(G)^2) = |V|`.
- `SimpleGraph.contraposition_iff_ge_minFac`: equivalence between uniform nonnegativity of the
  orbit weights on `l.divisors.erase l` and `2 + 2 / (l.minFac - 2) ≤ k`.
- `SimpleGraph.Connected.iso_cycleGraph_or_three_regular_of_isGroverPeriodicWith_two_mul`: main
  classification theorem for connected `k`-regular graphs with minimal Grover period `2 * l`
  (`Odd l`).
- `SimpleGraph.Connected.nonempty_iso_cycleGraph_of_isGroverPeriodicWith_two_mul_of_not_three_dvd`:
  cycle-graph characterization when `¬ 3 ∣ l`.
- `SimpleGraph.ExistsTwoMulPeriodicCubicGraph`,
  `SimpleGraph.existsTwoMulPeriodicCubicGraph_def`,
  `SimpleGraph.existsTwoMulPeriodicCubicGraph_iff`: Section 5 existence predicate for
  `2 * l`-periodic connected cubic graphs.

## Source correspondence

Corresponds to `main.tex`:
- Equation (6) (lines 689–711, refined by splitting `d' = l` from `l.divisors.erase l`):
  `SimpleGraph.card_two_mul_eq_sum_totient_orbit`.
- Equation (7) (lines 712–746, refined by splitting `d' = l` from `l.divisors.erase l`):
  `SimpleGraph.four_mul_trace_symNormAdjMatrix_sq_eq`.
- Orbit-balance identity (lines 747–757):
  `SimpleGraph.sum_orbit_balance_of_regular_of_isGroverPeriodicWith_two_mul`.
- Equations (8) ↔ (9) (lines 760–792):
  `SimpleGraph.contraposition_iff_ge_minFac`.
- Theorem 1.1 (lines 142–149) and Theorem 4.10 (lines 665–674):
  `SimpleGraph.Connected.iso_cycleGraph_or_three_regular_of_isGroverPeriodicWith_two_mul`.
- Remark (lines 150–151):
  `SimpleGraph.Connected.nonempty_iso_cycleGraph_of_isGroverPeriodicWith_two_mul_of_not_three_dvd`.
- Question 4.11 (lines 808–816):
  `SimpleGraph.ExistsTwoMulPeriodicCubicGraph` and API.
-/

@[expose] public section

open scoped Finset Real ArithmeticFunction.Moebius
open Matrix Polynomial

namespace Papers.arxiv_2307_13227

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Orbit Partition and Second-Moment Identities -/

section OrbitEquations

private noncomputable def cosOrbitRe (n d : ℕ) : Finset ℝ :=
  (Complex.cyclotomicGalOrbit n (Complex.cyclotomicCos n d : ℂ)).image Complex.re

private lemma mem_cosOrbitRe_iff {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hd0 : d ≠ 0) (r : ℝ) :
    r ∈ cosOrbitRe n d ↔
      (r : ℂ) ∈ Complex.cyclotomicGalOrbit n (Complex.cyclotomicCos n d : ℂ) := by
  rw [cosOrbitRe, Finset.mem_image]
  refine ⟨?_, fun hr ↦ ⟨(r : ℂ), hr, Complex.ofReal_re r⟩⟩
  rintro ⟨α, hα, rfl⟩
  rwa [Complex.mem_real_of_mem_cyclotomicGalOrbit_cos hn hd hd0 hα]

private lemma pairwiseDisjoint_cosOrbitRe {n : ℕ} (hn : 0 < n) :
    (n.divisors : Set ℕ).PairwiseDisjoint (cosOrbitRe n) := by
  intro d₁ hd₁ d₂ hd₂ hne
  rw [Finset.mem_coe, Nat.mem_divisors] at hd₁ hd₂
  have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero fun h0 ↦ hn.ne' (zero_dvd_iff.mp (h0 ▸ hd₁.1))
  have hd₂_pos : 0 < d₂ := Nat.pos_of_ne_zero fun h0 ↦ hn.ne' (zero_dvd_iff.mp (h0 ▸ hd₂.1))
  have hd₁_mem : (d₁ : ℤ) ∈ Nat.posDivisors n :=
    (Nat.mem_posDivisors_iff hn _).mpr ⟨Int.natCast_pos.mpr hd₁_pos, Int.ofNat_dvd.mpr hd₁.1⟩
  have hd₂_mem : (d₂ : ℤ) ∈ Nat.posDivisors n :=
    (Nat.mem_posDivisors_iff hn _).mpr ⟨Int.natCast_pos.mpr hd₂_pos, Int.ofNat_dvd.mpr hd₂.1⟩
  have hdisj := Complex.disjoint_cyclotomicGalOrbit_cos_of_mem_posDivisors hn hd₁_mem hd₂_mem hne
  refine Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ Finset.disjoint_left.mp hdisj
    ((mem_cosOrbitRe_iff hn.ne' hd₁.1 hd₁_pos.ne' r).mp hr₁)
    ((mem_cosOrbitRe_iff hn.ne' hd₂.1 hd₂_pos.ne' r).mp hr₂)

private lemma image_range_cyclotomicCos_eq_biUnion_cosOrbitRe {l : ℕ} (hl : 0 < l) :
    (Finset.range (l + 1)).image (fun j : ℕ ↦ Complex.cyclotomicCos (2 * l) j) =
      (2 * l).divisors.biUnion (cosOrbitRe (2 * l)) := by
  have h2l_pos : 0 < 2 * l := by omega
  ext r
  rw [Finset.mem_image, Finset.mem_biUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, _, rfl⟩
    set d := Nat.gcd j (2 * l)
    have hd_dvd : d ∣ 2 * l := Nat.gcd_dvd_right j (2 * l)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right j h2l_pos
    refine ⟨d, Nat.mem_divisors.mpr ⟨hd_dvd, h2l_pos.ne'⟩, ?_⟩
    exact (mem_cosOrbitRe_iff h2l_pos.ne' hd_dvd hd_pos.ne' _).mpr
      (Complex.cyclotomicCos_mem_cyclotomicGalOrbit_gcd h2l_pos j)
  · rintro ⟨d, hd, hr⟩
    rw [Nat.mem_divisors] at hd
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ h2l_pos.ne' (zero_dvd_iff.mp (h0 ▸ hd.1))
    have hmem := (mem_cosOrbitRe_iff h2l_pos.ne' hd.1 hd_pos.ne' r).mp hr
    obtain ⟨k, hk_le, hk_eq⟩ :=
      Complex.exists_cyclotomicCos_of_mem_cyclotomicGalOrbit_cos_dvd h2l_pos.ne' hd.1
        hd_pos.ne' hmem
    exact ⟨k, Finset.mem_range.mpr (by omega), Complex.ofReal_injective hk_eq.symm⟩

private lemma sum_count_cyclotomicCos_mul_eq_sum_divisors {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k l : ℕ}
    (hreg : G.IsRegularOfDegree k) (hl : 0 < l) {M : Type*} [AddCommMonoid M]
    (f : ℝ → M) :
    ∑ j ∈ Finset.range (l + 1),
        G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) j) •
          f (Complex.cyclotomicCos (2 * l) j) =
      ∑ d ∈ (2 * l).divisors,
        G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) d) •
          ∑ x ∈ cosOrbitRe (2 * l) d, f x := by
  have h2l_pos : 0 < 2 * l := by omega
  have hinj :
      Set.InjOn (fun j : ℕ ↦ Complex.cyclotomicCos (2 * l) j) (Finset.range (l + 1) : Set ℕ) :=
    (cyclotomicCos_strictAntiOn_le hl).injOn.mono fun j hj ↦
      Nat.lt_succ_iff.mp (by simpa using hj)
  rw [← Finset.sum_image (f := fun x ↦ G.symNormAdjMatrix.charpoly.roots.count x • f x)
    (fun a ha b hb hab ↦ hinj ha hb hab),
    image_range_cyclotomicCos_eq_biUnion_cosOrbitRe hl,
    Finset.sum_biUnion (pairwiseDisjoint_cosOrbitRe h2l_pos)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Nat.mem_divisors] at hd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ h2l_pos.ne' (zero_dvd_iff.mp (h0 ▸ hd.1))
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx_mem := (mem_cosOrbitRe_iff h2l_pos.ne' hd.1 hd_pos.ne' x).mp hx
  rw [count_roots_symNormAdjMatrix_eq_of_mem_cyclotomicGalOrbit G hreg hx_mem]

private lemma sum_divisors_two_mul_of_odd {l : ℕ} (hl_odd : Odd l) {M : Type*}
    [AddCommMonoid M] (g : ℕ → M) :
    ∑ d ∈ (2 * l).divisors, g d =
      (g l + g (2 * l)) + ∑ d' ∈ l.divisors.erase l, (g d' + g (2 * d')) := by
  rw [Nat.divisors_two_mul_of_odd hl_odd,
    Finset.sum_union (Nat.disjoint_divisors_two_mul_image hl_odd),
    Finset.sum_image (fun a _ b _ hab ↦ by omega), ← Finset.sum_add_distrib]
  have hl_mem : l ∈ l.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hl_odd.pos.ne'⟩
  exact (Finset.add_sum_erase l.divisors (fun d' ↦ g d' + g (2 * d')) hl_mem).symm

private lemma cosOrbitRe_two_mul_half {l : ℕ} (hl : 0 < l) :
    cosOrbitRe (2 * l) l = {-1} := by
  rw [cosOrbitRe, Complex.cyclotomicGalOrbit_cos_two_mul_half hl, Finset.image_singleton]
  norm_num

private lemma cosOrbitRe_two_mul_self {l : ℕ} (hl : 0 < l) :
    cosOrbitRe (2 * l) (2 * l) = {1} := by
  rw [cosOrbitRe, Complex.cyclotomicGalOrbit_cos_self (by omega), Finset.image_singleton]
  norm_num

private lemma odd_three_le_div_of_mem_divisors_erase {l d' : ℕ} (hl_odd : Odd l)
    (hd' : d' ∈ l.divisors.erase l) :
    d' ∣ l ∧ 0 < d' ∧ Odd (l / d') ∧ 3 ≤ l / d' ∧ l / d' ∣ l := by
  rw [Finset.mem_erase, Nat.mem_divisors] at hd'
  rcases hd' with ⟨hne, hd_dvd, hl0⟩
  have hd_pos : 0 < d' := Nat.pos_of_ne_zero fun h0 ↦ hl0 (zero_dvd_iff.mp (h0 ▸ hd_dvd))
  set q := l / d'
  have hq_dvd : q ∣ l := Nat.div_dvd_of_dvd hd_dvd
  have hq_odd : Odd q := hl_odd.of_dvd_nat hq_dvd
  have hmul : d' * q = l := Nat.mul_div_cancel' hd_dvd
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hl_odd.pos hd_dvd) hd_pos
  have hq_ne1 : q ≠ 1 := fun h1 ↦ hne (by simpa [h1] using hmul)
  have hq_ne2 : q ≠ 2 := fun h2 ↦ (Nat.not_even_iff_odd.mpr hq_odd) (h2 ▸ even_two)
  have hq3 : 3 ≤ q := by omega
  exact ⟨hd_dvd, hd_pos, hq_odd, hq3, hq_dvd⟩

private lemma two_mul_card_cosOrbitRe_of_mem_divisors_erase {l d' : ℕ} (hl_odd : Odd l)
    (hd' : d' ∈ l.divisors.erase l) :
    2 * (cosOrbitRe (2 * l) d').card = (l / d').totient ∧
      2 * (cosOrbitRe (2 * l) (2 * d')).card = (l / d').totient := by
  have hl_pos : 0 < l := hl_odd.pos
  obtain ⟨hd_dvd, _, hq_odd, hq3, hq_dvd⟩ := odd_three_le_div_of_mem_divisors_erase hl_odd hd'
  have hmul : d' * (l / d') = l := Nat.mul_div_cancel' hd_dvd
  have hd1 : (2 * l) / (2 * (l / d')) = d' := by
    rw [show 2 * l = d' * (2 * (l / d')) by calc 2 * l = 2 * (d' * (l / d')) := by rw [hmul]
      _ = d' * (2 * (l / d')) := by ring, Nat.mul_div_cancel _ (by omega)]
  have hd2 : (2 * l) / (l / d') = 2 * d' := by
    rw [show 2 * l = (2 * d') * (l / d') by calc 2 * l = 2 * (d' * (l / d')) := by rw [hmul]
      _ = (2 * d') * (l / d') := by ring, Nat.mul_div_cancel _ (by omega)]
  have hcard1 :
      2 * (cosOrbitRe (2 * l) d').card = (2 * (l / d')).totient := by
    have h := Complex.card_image_re_cyclotomicGalOrbit_cos_dvd (by omega : 0 < 2 * l)
      (by omega : 3 ≤ 2 * (l / d')) (Nat.mul_dvd_mul_left 2 hq_dvd)
    rwa [hd1] at h
  have hcard2 :
      2 * (cosOrbitRe (2 * l) (2 * d')).card = (l / d').totient := by
    have h := Complex.card_image_re_cyclotomicGalOrbit_cos_dvd (by omega : 0 < 2 * l) hq3
      (hq_dvd.trans (dvd_mul_left l 2))
    rwa [hd2] at h
  rw [Nat.totient_two_mul_of_odd hq_odd] at hcard1
  exact ⟨hcard1, hcard2⟩

private lemma four_mul_sum_sq_cosOrbitRe_of_mem_divisors_erase {l d' : ℕ} (hl_odd : Odd l)
    (hd' : d' ∈ l.divisors.erase l) :
    4 * ∑ x ∈ cosOrbitRe (2 * l) d', x ^ 2 = (μ (l / d') : ℝ) + ((l / d').totient : ℝ) ∧
      4 * ∑ x ∈ cosOrbitRe (2 * l) (2 * d'), x ^ 2 =
        (μ (l / d') : ℝ) + ((l / d').totient : ℝ) := by
  have hl_pos : 0 < l := hl_odd.pos
  obtain ⟨hd_dvd, hd_pos, hq_odd, hq3, _⟩ := odd_three_le_div_of_mem_divisors_erase hl_odd hd'
  have horb1 :
      cosOrbitRe (2 * l) d' =
        (Complex.cyclotomicGalOrbit (2 * (l / d'))
          (Complex.cyclotomicCos (2 * (l / d')) 1 : ℂ)).image Complex.re := by
    have h := (Complex.cyclotomicGalOrbit_dvd_eq (n := 2 * l) (m := d') (by omega) hd_pos
      (hd_dvd.trans (dvd_mul_left l 2))).2.1
    rw [Nat.mul_div_assoc 2 hd_dvd] at h
    rw [cosOrbitRe, h]
  have horb2 :
      cosOrbitRe (2 * l) (2 * d') =
        (Complex.cyclotomicGalOrbit (l / d')
          (Complex.cyclotomicCos (l / d') 1 : ℂ)).image Complex.re := by
    have h := (Complex.cyclotomicGalOrbit_dvd_eq (n := 2 * l) (m := 2 * d') (by omega)
      (by omega) (Nat.mul_dvd_mul_left 2 hd_dvd)).2.1
    rw [Nat.mul_div_mul_left l d' two_pos] at h
    rw [cosOrbitRe, h]
  refine ⟨?_, ?_⟩
  · rw [horb1]
    exact Complex.real_sum_sq_cyclotomicGalOrbit_cos_two_mul_of_odd hq_odd hq3
  · rw [horb2]
    exact Complex.real_sum_sq_cyclotomicGalOrbit_cos_of_odd hq_odd hq3

/-- Exact orbit-multiplicity decomposition of `2 * Fintype.card V` for a connected `k`-regular
finite graph with minimal Grover period `2 * l` (`Odd l`, `3 ≤ l`). Splits the boundary divisor
`d' = l` (whose orbits `{±1}` have size `1`) from `l.divisors.erase l`. -/
theorem card_two_mul_eq_sum_totient_orbit {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {k l : ℕ}
    (hreg : G.IsRegularOfDegree k) (hl_odd : Odd l) (hl3 : 3 ≤ l)
    (hper : G.IsGroverPeriodicWith (2 * l)) :
    2 * Fintype.card V =
      2 * (G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) l) +
        G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) (2 * l))) +
      ∑ d' ∈ l.divisors.erase l, (l / d').totient *
        (G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) d') +
          G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) (2 * d'))) := by
  have hl_pos : 0 < l := by omega
  have h2 : 2 ≤ Fintype.card V :=
    Connected.two_le_card_of_isGroverPeriodicWith_two_mul hconn hper
  have hsum := Connected.sum_count_cyclotomicCos_eq_card hconn h2 hl_pos hper.pow_eq_one
  have hpart := sum_count_cyclotomicCos_mul_eq_sum_divisors hreg hl_pos (fun _ : ℝ ↦ (1 : ℕ))
  simp only [smul_eq_mul, mul_one, Finset.sum_const] at hpart
  rw [hsum] at hpart
  rw [hpart, Finset.mul_sum]
  simp_rw [show ∀ d : ℕ,
      2 * (G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) d) *
        (cosOrbitRe (2 * l) d).card) =
      (2 * (cosOrbitRe (2 * l) d).card) *
        G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) d) from
    fun _ ↦ by ring]
  rw [sum_divisors_two_mul_of_odd hl_odd, cosOrbitRe_two_mul_half hl_pos,
    cosOrbitRe_two_mul_self hl_pos, Finset.card_singleton, Finset.card_singleton]
  have htail :
      ∑ d' ∈ l.divisors.erase l,
        (2 * (cosOrbitRe (2 * l) d').card *
            G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) d') +
          2 * (cosOrbitRe (2 * l) (2 * d')).card *
            G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) (2 * d'))) =
      ∑ d' ∈ l.divisors.erase l, (l / d').totient *
        (G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) d') +
          G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) (2 * d'))) := by
    refine Finset.sum_congr rfl fun d' hd' ↦ ?_
    obtain ⟨hc1, hc2⟩ := two_mul_card_cosOrbitRe_of_mem_divisors_erase hl_odd hd'
    rw [hc1, hc2, mul_add]
  simp only [Nat.cast_mul, Nat.cast_ofNat] at htail ⊢
  rw [htail]
  ring

/-- Exact second-moment identity for `4 * (G.symNormAdjMatrix ^ 2).trace` on a connected
`k`-regular finite graph with minimal Grover period `2 * l` (`Odd l`, `3 ≤ l`). Splits the
boundary divisor `d' = l` from `l.divisors.erase l`. -/
theorem four_mul_trace_symNormAdjMatrix_sq_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {k l : ℕ}
    (hreg : G.IsRegularOfDegree k) (hl_odd : Odd l) (hl3 : 3 ≤ l)
    (hper : G.IsGroverPeriodicWith (2 * l)) :
    4 * (G.symNormAdjMatrix ^ 2).trace =
      4 * ((G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) l) : ℝ) +
        (G.symNormAdjMatrix.charpoly.roots.count
          (Complex.cyclotomicCos (2 * l) (2 * l)) : ℝ)) +
      ∑ d' ∈ l.divisors.erase l, ((μ (l / d') : ℝ) + ((l / d').totient : ℝ)) *
        ((G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) d') : ℝ) +
          (G.symNormAdjMatrix.charpoly.roots.count
            (Complex.cyclotomicCos (2 * l) (2 * d')) : ℝ)) := by
  have hl_pos : 0 < l := by omega
  have h2 : 2 ≤ Fintype.card V :=
    Connected.two_le_card_of_isGroverPeriodicWith_two_mul hconn hper
  have h2k : 2 ≤ k :=
    Connected.two_le_degree_of_isGroverPeriodicWith_of_two_lt hconn hreg hper (by omega)
  have hk_pos : 0 < k := by omega
  have hsq :=
    Connected.sum_count_cyclotomicCos_mul_sq_of_regular hconn h2 hreg hk_pos hl_pos hper.pow_eq_one
  rw [G.trace_symNormAdjMatrix_sq_of_regular hreg hk_pos, ← hsq]
  have hpart := sum_count_cyclotomicCos_mul_eq_sum_divisors hreg hl_pos (fun x : ℝ ↦ x ^ 2)
  simp only [nsmul_eq_mul] at hpart
  rw [hpart, Finset.mul_sum]
  simp_rw [show ∀ d : ℕ,
      4 * ((G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) d) : ℝ) *
        ∑ x ∈ cosOrbitRe (2 * l) d, x ^ 2) =
      (4 * ∑ x ∈ cosOrbitRe (2 * l) d, x ^ 2) *
        (G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) d) : ℝ) from
    fun _ ↦ by ring]
  rw [sum_divisors_two_mul_of_odd hl_odd, cosOrbitRe_two_mul_half hl_pos,
    cosOrbitRe_two_mul_self hl_pos, Finset.sum_singleton, Finset.sum_singleton]
  have htail :
      ∑ d' ∈ l.divisors.erase l,
        ((4 * ∑ x ∈ cosOrbitRe (2 * l) d', x ^ 2) *
            (G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) d') : ℝ) +
          (4 * ∑ x ∈ cosOrbitRe (2 * l) (2 * d'), x ^ 2) *
            (G.symNormAdjMatrix.charpoly.roots.count
              (Complex.cyclotomicCos (2 * l) (2 * d')) : ℝ)) =
      ∑ d' ∈ l.divisors.erase l, ((μ (l / d') : ℝ) + ((l / d').totient : ℝ)) *
        ((G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) d') : ℝ) +
          (G.symNormAdjMatrix.charpoly.roots.count
            (Complex.cyclotomicCos (2 * l) (2 * d')) : ℝ)) := by
    refine Finset.sum_congr rfl fun d' hd' ↦ ?_
    obtain ⟨hs1, hs2⟩ := four_mul_sum_sq_cosOrbitRe_of_mem_divisors_erase hl_odd hd'
    rw [hs1, hs2, mul_add]
  simp only [Nat.cast_mul, Nat.cast_ofNat] at htail ⊢
  rw [htail]
  norm_num [← mul_add]

/-- Integer orbit-balance identity for a connected `k`-regular finite graph with minimal Grover
period `2 * l` (`Odd l`, `3 ≤ l`), obtained by combining the handshaking trace formula
`k * tr(T(G)^2) = |V|` with the orbit-count and second-moment formulas. -/
theorem sum_orbit_balance_of_regular_of_isGroverPeriodicWith_two_mul {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {k l : ℕ}
    (hreg : G.IsRegularOfDegree k) (hl_odd : Odd l) (hl3 : 3 ≤ l)
    (hper : G.IsGroverPeriodicWith (2 * l)) :
    ∑ d' ∈ l.divisors.erase l,
      ((k : ℤ) * (μ (l / d') + ((l / d').totient : ℤ)) - 2 * ((l / d').totient : ℤ)) *
        ((G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) d') : ℤ) +
          (G.symNormAdjMatrix.charpoly.roots.count
            (Complex.cyclotomicCos (2 * l) (2 * d')) : ℤ)) =
      -4 * ((k : ℤ) - 1) *
        ((G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) l) : ℤ) +
          (G.symNormAdjMatrix.charpoly.roots.count
            (Complex.cyclotomicCos (2 * l) (2 * l)) : ℤ)) := by
  have h2k : 2 ≤ k :=
    Connected.two_le_degree_of_isGroverPeriodicWith_of_two_lt hconn hreg hper (by omega)
  have hhand := mul_trace_symNormAdjMatrix_sq_of_regular G hreg (by omega : 0 < k)
  have hcard : (2 * (Fintype.card V : ℝ)) =
      2 * ((G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) l) : ℝ) +
        (G.symNormAdjMatrix.charpoly.roots.count
          (Complex.cyclotomicCos (2 * l) (2 * l)) : ℝ)) +
      ∑ d' ∈ l.divisors.erase l, ((l / d').totient : ℝ) *
        ((G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) d') : ℝ) +
          (G.symNormAdjMatrix.charpoly.roots.count
            (Complex.cyclotomicCos (2 * l) (2 * d')) : ℝ)) := by
    exact_mod_cast card_two_mul_eq_sum_totient_orbit hconn hreg hl_odd hl3 hper
  have htr := four_mul_trace_symNormAdjMatrix_sq_eq hconn hreg hl_odd hl3 hper
  have hcomb : (k : ℝ) * (4 * (G.symNormAdjMatrix ^ 2).trace) = 2 * (2 * (Fintype.card V : ℝ)) := by
    linarith
  rw [htr, hcard, mul_add (k : ℝ), Finset.mul_sum, mul_add (2 : ℝ), Finset.mul_sum] at hcomb
  apply Int.cast_injective (α := ℝ)
  push_cast
  have hdiff :
      ∑ d' ∈ l.divisors.erase l,
        ((k : ℝ) * ((μ (l / d') : ℝ) + ((l / d').totient : ℝ)) - 2 * ((l / d').totient : ℝ)) *
          ((G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) d') : ℝ) +
            (G.symNormAdjMatrix.charpoly.roots.count
              (Complex.cyclotomicCos (2 * l) (2 * d')) : ℝ)) =
      (∑ d' ∈ l.divisors.erase l,
        (k : ℝ) * (((μ (l / d') : ℝ) + ((l / d').totient : ℝ)) *
          ((G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) d') : ℝ) +
            (G.symNormAdjMatrix.charpoly.roots.count
              (Complex.cyclotomicCos (2 * l) (2 * d')) : ℝ)))) -
      (∑ d' ∈ l.divisors.erase l,
        2 * (((l / d').totient : ℝ) *
          ((G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) d') : ℝ) +
            (G.symNormAdjMatrix.charpoly.roots.count
              (Complex.cyclotomicCos (2 * l) (2 * d')) : ℝ)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    ring
  rw [hdiff]
  linarith

end OrbitEquations

/-! ### 2. Smallest-Prime-Factor Threshold and Main Classification -/

section Classification

/-- Equivalence between uniform nonnegativity of the orbit-balance coefficients across
`l.divisors.erase l` and the degree lower bound `2 + 2 / (l.minFac - 2) ≤ k` (`Odd l`, `3 ≤ l`). -/
theorem contraposition_iff_ge_minFac {k l : ℕ} (hl_odd : Odd l) (hl3 : 3 ≤ l) :
    (∀ d' ∈ l.divisors.erase l,
      (0 : ℝ) ≤ (k : ℝ) * ((μ (l / d') : ℝ) + ((l / d').totient : ℝ)) -
        2 * ((l / d').totient : ℝ)) ↔
      (2 : ℝ) + 2 / ((l.minFac : ℝ) - 2) ≤ (k : ℝ) := by
  set p := l.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ l := Nat.minFac_dvd l
  have hp2 : p ≠ 2 := fun h2 ↦
    (Nat.not_even_iff_odd.mpr hl_odd) (even_iff_two_dvd.mpr (h2 ▸ hp_dvd))
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpR : (0 : ℝ) < (p : ℝ) - 2 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  constructor
  · intro hall
    have hd0_lt : l / p < l := Nat.div_lt_self (by omega) hp.one_lt
    have hd0_mem : l / p ∈ l.divisors.erase l :=
      Finset.mem_erase.mpr ⟨hd0_lt.ne, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hp_dvd, by omega⟩⟩
    have hspec := hall (l / p) hd0_mem
    have hdiv : l / (l / p) = p := Nat.div_div_self hp_dvd (by omega)
    rw [hdiv, ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp] at hspec
    have hp1 : 1 ≤ p := by omega
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp1]
      norm_num
    rw [hcast] at hspec
    have hmul : 2 * ((p : ℝ) - 1) ≤ (k : ℝ) * ((p : ℝ) - 2) := by
      push_cast at hspec
      linarith
    rw [← div_le_iff₀ hpR] at hmul
    have hid : (2 * ((p : ℝ) - 1)) / ((p : ℝ) - 2) = 2 + 2 / ((p : ℝ) - 2) := by
      field_simp [hpR.ne']
      ring
    linarith
  · intro hk d' hd'
    obtain ⟨_, _, _, hq3, hql⟩ := odd_three_le_div_of_mem_divisors_erase hl_odd hd'
    set q := l / d'
    have h2_lt_k : (2 : ℝ) < (k : ℝ) := by
      have : 0 < 2 / ((p : ℝ) - 2) := div_pos (by norm_num) hpR
      linarith
    have htot_pos : 0 < q.totient := Nat.totient_pos.mpr (by omega)
    have htot2 : 2 ≤ q.totient := Nat.two_le_totient_of_three_le hq3
    by_cases hmu : 0 ≤ μ q
    · have hmuR : (0 : ℝ) ≤ (μ q : ℝ) := by exact_mod_cast hmu
      have htotR : (0 : ℝ) ≤ (q.totient : ℝ) := Nat.cast_nonneg _
      nlinarith
    · push Not at hmu
      have habs : |μ q| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
      have hmu_eq : μ q = -1 := by
        have := abs_le.mp habs
        omega
      set r := q.minFac
      have hr : r.Prime := Nat.minFac_prime (by omega)
      have hrq : r ∣ q := Nat.minFac_dvd q
      have hrl : r ∣ l := hrq.trans hql
      have hpr : p ≤ r := Nat.minFac_le_of_dvd hr.two_le hrl
      have hrtot_dvd : r - 1 ∣ q.totient := by
        rw [← Nat.totient_prime hr]
        exact Nat.totient_dvd_of_dvd hrq
      have hrtot_le : r - 1 ≤ q.totient := Nat.le_of_dvd htot_pos hrtot_dvd
      have hsub_le : (p : ℝ) - 2 ≤ (q.totient : ℝ) - 1 := by
        have hnat : p - 1 ≤ q.totient := by omega
        have hp1 : 1 ≤ p := by omega
        have hR : ((p - 1 : ℕ) : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast hnat
        have hc : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hp1]
          norm_num
        linarith
      have hqR : (0 : ℝ) < (q.totient : ℝ) - 1 := by linarith
      have hdiv_le : 2 / ((q.totient : ℝ) - 1) ≤ 2 / ((p : ℝ) - 2) :=
        div_le_div_of_nonneg_left (by norm_num) hpR hsub_le
      have hk_q : 2 + 2 / ((q.totient : ℝ) - 1) ≤ (k : ℝ) := by linarith
      have hmul_q : (2 + 2 / ((q.totient : ℝ) - 1)) * ((q.totient : ℝ) - 1) ≤
          (k : ℝ) * ((q.totient : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hk_q hqR.le
      have hid_q : (2 + 2 / ((q.totient : ℝ) - 1)) * ((q.totient : ℝ) - 1) =
          2 * (q.totient : ℝ) := by
        field_simp [hqR.ne']
        ring
      rw [hid_q] at hmul_q
      rw [hmu_eq]
      push_cast
      linarith

/-- **Main Classification Theorem**: Let `G` be a finite connected `k`-regular graph and `l` an odd
natural number. If `G` has minimal Grover period `2 * l`, then either `G` is isomorphic to the cycle
graph `cycleGraph (2 * l)` or `k = 3` and `3 ∣ l`. -/
theorem Connected.iso_cycleGraph_or_three_regular_of_isGroverPeriodicWith_two_mul
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {k l : ℕ} (hreg : G.IsRegularOfDegree k) (hl : Odd l)
    (hper : G.IsGroverPeriodicWith (2 * l)) :
    Nonempty (G ≃g cycleGraph (2 * l)) ∨ (k = 3 ∧ 3 ∣ l) := by
  rcases eq_or_ne l 1 with rfl | hl_ne1
  · obtain ⟨a, ha0, _, _, _, _, hsum, hcos⟩ :=
      Connected.exists_cosine_spectrum_of_isGroverPeriodicWith hconn hper
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum hcos
    have hc0 : Complex.cyclotomicCos (2 * 1) ((0 : ℕ) : ℤ) = 1 :=
      Complex.cyclotomicCos_zero_right 2
    have hc1 : Complex.cyclotomicCos (2 * 1) ((1 : ℕ) : ℤ) = -1 :=
      Complex.cyclotomicCos_two_one
    rw [hc0, hc1, ha0] at hcos
    have ha1R : (a 1 : ℝ) = 1 := by
      push_cast at hcos
      linarith
    have ha1 : a 1 = 1 := by exact_mod_cast ha1R
    have hcard : Fintype.card V = 2 := by omega
    exact Or.inl (Connected.nonempty_iso_cycleGraph_two_of_card_eq_two hconn hcard)
  · have hl3 : 3 ≤ l := by
      obtain ⟨t, rfl⟩ := hl
      omega
    have h2k : 2 ≤ k :=
      Connected.two_le_degree_of_isGroverPeriodicWith_of_two_lt hconn hreg hper (by omega)
    have hbal := sum_orbit_balance_of_regular_of_isGroverPeriodicWith_two_mul hconn hreg hl hl3 hper
    have hcount_one :
        G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) (2 * l)) = 1 := by
      rw [show (2 * (l : ℤ)) = ((2 * l : ℕ) : ℤ) from by push_cast; rfl,
        Complex.cyclotomicCos_self, ← Complex.cyclotomicCos_zero_right (2 * l)]
      exact Connected.count_cyclotomicCos_zero_of_isGroverPeriodicWith hconn hper
    have hrhs_neg :
        -4 * ((k : ℤ) - 1) *
          ((G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) l) : ℤ) +
            (G.symNormAdjMatrix.charpoly.roots.count
              (Complex.cyclotomicCos (2 * l) (2 * l)) : ℤ)) < 0 := by
      have hk1 : (1 : ℤ) ≤ (k : ℤ) - 1 := by omega
      have hX_pos :
          (1 : ℤ) ≤
            (G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) l) : ℤ) +
              (G.symNormAdjMatrix.charpoly.roots.count
                (Complex.cyclotomicCos (2 * l) (2 * l)) : ℤ) := by
        rw [hcount_one]
        omega
      nlinarith
    have hnot_all :
        ¬ ∀ d' ∈ l.divisors.erase l,
          (0 : ℝ) ≤ (k : ℝ) * ((μ (l / d') : ℝ) + ((l / d').totient : ℝ)) -
            2 * ((l / d').totient : ℝ) := by
      intro hall
      have hlhs_nn :
          0 ≤ ∑ d' ∈ l.divisors.erase l,
            ((k : ℤ) * (μ (l / d') + ((l / d').totient : ℤ)) - 2 * ((l / d').totient : ℤ)) *
              ((G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) d') : ℤ) +
                (G.symNormAdjMatrix.charpoly.roots.count
                  (Complex.cyclotomicCos (2 * l) (2 * d')) : ℤ)) := by
        refine Finset.sum_nonneg fun d' hd' ↦ mul_nonneg ?_ (by positivity)
        have hR := hall d' hd'
        have hcast :
            ((0 : ℤ) : ℝ) ≤
              (((k : ℤ) * (μ (l / d') + ((l / d').totient : ℤ)) -
                2 * ((l / d').totient : ℤ) : ℤ) : ℝ) := by
          push_cast
          exact hR
        exact Int.cast_le.mp hcast
      linarith [hbal, hrhs_neg, hlhs_nn]
    rw [contraposition_iff_ge_minFac hl hl3, not_le] at hnot_all
    set p := l.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ l := Nat.minFac_dvd l
    have hp2 : p ≠ 2 := fun h2 ↦
      (Nat.not_even_iff_odd.mpr hl) (even_iff_two_dvd.mpr (h2 ▸ hp_dvd))
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    by_cases hp_eq3 : p = 3
    · have h3_dvd : 3 ∣ l := hp_eq3 ▸ hp_dvd
      have hk_le3 : k ≤ 3 := by
        rw [hp_eq3] at hnot_all
        norm_num at hnot_all
        omega
      rcases show k = 2 ∨ k = 3 by omega with rfl | rfl
      · exact Or.inl
          (Connected.nonempty_iso_cycleGraph_of_two_regular_of_isGroverPeriodicWith
            hconn hreg hper).2
      · exact Or.inr ⟨rfl, h3_dvd⟩
    · have hp4 : p ≠ 4 := fun h4 ↦ absurd (h4 ▸ hp) (by decide)
      have hp5 : 5 ≤ p := by omega
      have hpR : (3 : ℝ) ≤ (p : ℝ) - 2 := by
        have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
        linarith
      have hk_lt3 : (k : ℝ) < 3 := by
        have hfrac : 2 / ((p : ℝ) - 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      have hk_eq2 : k = 2 := by
        have hkR : (k : ℝ) < ((3 : ℕ) : ℝ) := hk_lt3
        have hk3 : k < 3 := Nat.cast_lt.mp hkR
        omega
      subst hk_eq2
      exact Or.inl
        (Connected.nonempty_iso_cycleGraph_of_two_regular_of_isGroverPeriodicWith
          hconn hreg hper).2

/-- When `l` is an odd natural number not divisible by `3`, every finite connected `k`-regular graph
with minimal Grover period `2 * l` is isomorphic to the cycle graph `cycleGraph (2 * l)`. -/
theorem Connected.nonempty_iso_cycleGraph_of_isGroverPeriodicWith_two_mul_of_not_three_dvd
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {k l : ℕ} (hreg : G.IsRegularOfDegree k) (hl : Odd l)
    (hndvd : ¬ 3 ∣ l) (hper : G.IsGroverPeriodicWith (2 * l)) :
    Nonempty (G ≃g cycleGraph (2 * l)) := by
  rcases Connected.iso_cycleGraph_or_three_regular_of_isGroverPeriodicWith_two_mul
      hconn hreg hl hper with
    h | ⟨_, h3⟩
  · exact h
  · exact (hndvd h3).elim

end Classification

/-! ### 3. Section 5 Open Question Predicate -/

section OpenQuestion

/-- Existence of a finite connected `3`-regular graph with minimal Grover period `2 * l`. -/
def ExistsTwoMulPeriodicCubicGraph (l : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    G.Connected ∧ G.IsRegularOfDegree 3 ∧ G.IsGroverPeriodicWith (2 * l)

/-- Definitional unfolding of `SimpleGraph.ExistsTwoMulPeriodicCubicGraph`. -/
lemma existsTwoMulPeriodicCubicGraph_def (l : ℕ) :
    ExistsTwoMulPeriodicCubicGraph l =
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
        (_ : DecidableRel G.Adj),
        G.Connected ∧ G.IsRegularOfDegree 3 ∧ G.IsGroverPeriodicWith (2 * l) := rfl

/-- Logical characterization of `SimpleGraph.ExistsTwoMulPeriodicCubicGraph`. -/
@[simp, grind =]
theorem existsTwoMulPeriodicCubicGraph_iff (l : ℕ) :
    ExistsTwoMulPeriodicCubicGraph l ↔
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
        (_ : DecidableRel G.Adj),
        G.Connected ∧ G.IsRegularOfDegree 3 ∧ G.IsGroverPeriodicWith (2 * l) := Iff.rfl

end OpenQuestion

end SimpleGraph

end Papers.arxiv_2307_13227
